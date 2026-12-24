#!/usr/bin/env python3
"""Compare the imported axiom cache with direct, root-independent reachability.
The raw table is immutable. No cached exception may be accepted without a direct
call to the stock collector with extension imports disabled and a graph witness.
"""
from pathlib import Path
from graph import Graph,gztext
from collections import defaultdict,Counter,deque
from array import array
from itertools import chain
import sys, csv, gzip, json
if not __debug__:raise RuntimeError('Run without -O')
sys.setrecursionlimit(5000)
if len(sys.argv)!=3 or sys.argv[2] not in ('select','confirm'):raise SystemExit('expected records and select or confirm')
rec=Path(sys.argv[1]);r=rec/'axiom-review';r.mkdir(exist_ok=True)
g=Graph(rec/'kernel-dependencies.tsv.gz')
allowed=['propext','Classical.choice','Quot.sound']
n=len(g.names)
def mask(s):
    vals=set(filter(None,s.split(',')))
    assert vals<=set(allowed),(s,vals)
    return sum(1<<i for i,a in enumerate(allowed) if a in vals)
def show(m):return ','.join(a for i,a in enumerate(allowed) if m & (1<<i))
def data(file):
    with (gzip.open(file,'rt',encoding='utf8') if file.suffix=='.gz' else file.open(encoding='utf8')) as f:
        yield from csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE)
# Mirror the branch cases of the pinned distribution's Lean/Util/CollectAxioms.lean.
# In particular, follow inductive-to-constructor and constructor-to-type references.
def deps(i):
    if g.kind[i]=='quot':return ()
    if g.kind[i] in ('def','thm','opaque','ind'):return chain(g.ty[i],g.pf[i])
    assert g.kind[i] in ('ctor','rec','axiom')
    return g.ty[i]
assert set(g.names[i] for i,k in enumerate(g.kind) if k=='axiom')==set(allowed)
assert not any(g.kind[i]=='axiom' for i in g.proj)
assert not set('sorryAx Lean.sorryAx ofReduceBool ofReduceNat Lean.ofReduceBool Lean.ofReduceNat'.split())&g.idx.keys()
rev=[array('I') for _ in g.names]
for i in range(n):
    for j in deps(i):rev[j].append(i)
fixed=bytearray(n)
witness=[]
for k,a in enumerate(allowed):
    bit=1<<k
    root=g.idx[a];q=deque([root])
    parent=array('i',[-1])*n
    parent[root]=root
    while q:
        j=q.popleft()
        fixed[j]|=bit
        for i in rev[j]:
            if parent[i]<0:
                parent[i]=j;q.append(i)
    witness.append(parent)
assert all(not (fixed[j]&~fixed[i]) for i in range(n) for j in deps(i))
raw={};order=defaultdict(list)
for x in data(rec/'lean-axioms.tsv.gz'):
    i=g.idx[x['name']]
    assert i in g.proj and i not in raw and g.mod[i]==x['module']
    raw[i]=mask(x['axioms'])
assert set(raw)==g.proj
for i in sorted(g.proj):order[g.mod[i]].append(i)
diff={i for i in raw if raw[i]!=fixed[i]}
affected={g.mod[i] for i in diff}
kinds=Counter(g.kind[i] for i in diff)
print('Raw imported cache:',len(raw),'matched',len(raw)-len(diff),'differences',len(diff),'in',len(affected),'modules',dict(kinds))
assert len(diff)==27 and len(affected)==7 and kinds=={'ctor':20,'ind':2,'def':3,'thm':2},kinds
assert all(raw[i]==0 and fixed[i]==7 for i in diff)
assert {g.names[i] for i in diff if g.kind[i]=='thm'}=={
 'EMClassification.Tod4.LocalPrimitiveCover.open_U','EMClassification.Tod4.LocalPrimitiveCover.mem_U'}
targets=[l.split('\t')[1] for l in Path('verification/targets.tsv').read_text().splitlines()]
chosen=[g.names[i] for i in sorted(diff)]+targets
assert len(set(chosen))==36
selection=''.join(name+'\n' for name in chosen)
if sys.argv[2]=='select':
    (r/'roots.txt').write_text(selection)
    print('Selected every differing name and all nine public targets for isolated stock collection.')
    sys.exit()
assert (r/'roots.txt').read_text()==selection
log=(r/'isolated.log').read_text()
assert 'PASS stock collector on 36 separate roots without imported summaries' in log and 'Exit status: 0' in log
uncached={}
for x in data(r/'isolated.tsv'):
    i=g.idx[x['name']]
    assert i not in uncached
    uncached[i]=mask(x['axioms'])
    assert uncached[i]==fixed[i]==7,x
assert [g.names[i] for i in uncached]==chosen
print('PASS separate stock queries',len(uncached),'including all',len(diff),'cache differences and all nine targets.')
# Compare the per-module shared-cache traversal to the observed cached value.
# The module table preserves constants.foldStage2 order for these private objects.
# For a local cycle the in-progress name has an empty entry. We independently
# compute a second pass starting at each differing root without reusing that cache.
cache={};active=set();stack=[];cycles=[];cross=0
def visit(i):
    if g.mod[i]!=mod:return raw.get(i,fixed[i])
    if i in cache:
        if i in active and mod in affected:
            cycles.append((mod,stack[0],stack[-1],i,len(stack)))
        return cache[i]
    active.add(i);stack.append(i);cache[i]=0
    total=0
    for j in deps(i):total|=visit(j)
    cache[i]=total
    stack.pop();active.remove(i)
    return total
for mod,ids in sorted(order.items()):
    cache={}
    for i in ids:visit(i)
    assert not active and not stack
    assert set(cache)==set(ids)
    for i in ids:
        assert cache[i]==raw[i],(mod,g.names[i],cache[i],raw[i])
        cross+=1
assert cross==len(g.proj)
assert {m for m,*_ in cycles}==affected
print('PASS modeled shared export-cache traversal matches all',cross,'merged project names.')
with (r/'cycles.tsv').open('w') as f:
    f.write('module\tstartingRoot\tcallingName\tinProgressName\tstackDepth\n')
    for mod,root,caller,dep,depth in cycles:
        assert dep in deps(caller)
        f.write('\t'.join([mod,g.names[root],g.names[caller],g.names[dep],str(depth)])+'\n')
cycles=[]
with (r/'differences.tsv').open('w') as f,(r/'witnesses.tsv').open('w') as p:
    f.write('id\tname\tmodule\tkind\timportedCache\tfreshRootModel\tuncachedLean\treachability\n')
    p.write('name\taxiom\tedges\tpath\n')
    for i in sorted(diff):
        mod=g.mod[i];cache={}
        result=visit(i)
        assert result==fixed[i]==uncached[i]
        f.write('\t'.join([str(i),g.names[i],mod,g.kind[i],show(raw[i]),show(result),show(uncached[i]),show(fixed[i])])+'\n')
        for j,a in enumerate(allowed):
            q=[i]
            while q[-1]!=g.idx[a]:
                parent=witness[j][q[-1]]
                assert parent in deps(q[-1]) and parent not in q
                q.append(parent)
            p.write(f'{g.names[i]}\t{a}\t{len(q)-1}\t'+' → '.join(g.names[k] for k in q)+'\n')
print('PASS every divergent cache entry is reproduced, individually reevaluated and supported by explicit paths to each of the three axioms.')
with gztext(rec/'verified-axioms.tsv.gz') as f:
    header=['name','module','theorem','axioms','selectionLine','selectionColumn','rangeStart','rangeEnd','collection']
    f.write('\t'.join(header)+'\n')
    for x in data(rec/'lean-axioms.tsv.gz'):
        i=g.idx[x['name']]
        if i in uncached:
            x['axioms']=show(uncached[i]);x['collection']='stock-isolated'
        else:x['collection']='stock-import'
        assert mask(x['axioms'])==fixed[i]
        f.write('\t'.join(x[k] for k in header)+'\n')
print('PASS verified-axioms.tsv.gz uses stock results with origin labels. The raw imported table remains in lean-axioms.tsv.gz.')
print('PASS no extra axiom in either table. Only the full dependency closure is used for assurance.')

