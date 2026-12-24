#!/usr/bin/env python3
"""Second, offline check of the recorded declaration graph and path witnesses.
Reads no Lean objects. Does not import any of the graph construction scripts.
Run at project root, pass directory of extracted records. --record adds the
shortest paths to each standard axiom, indexed by declaration id.
"""
import sys,collections,csv,gzip,hashlib,io,json,argparse
from array import array
from pathlib import Path
if not __debug__:raise RuntimeError('Run without -O')
ap=argparse.ArgumentParser()
ap.add_argument('records',type=Path)
ap.add_argument('--record',action='store_true')
args=ap.parse_args()
E=args.records
def rows(name):
    with (gzip.open(E/name,'rt',encoding='utf-8') if name.endswith('.gz') else (E/name).open(encoding='utf-8')) as src:
        yield from csv.DictReader(src,delimiter='\t',quoting=csv.QUOTE_NONE)
def stats(name):return json.loads((E/name).read_text())
csv.field_size_limit(1<<26)
tr=stats('trust.json')
a=stats('anchors.json')
targets=dict(l.split('\t') for l in Path('verification/targets.tsv').read_text().splitlines())
modules=Path('verification/modules.txt').read_text().splitlines()
allowed=['propext','Classical.choice','Quot.sound']
assert len(targets)==9 and len(modules)==12264 and set(targets)==set(a['roots'])
names=[];safe=[];kinds=[];src=[];tt=[];bb=[];headers={}
with gzip.open(E/'kernel-dependencies.tsv.gz','rt',encoding='utf-8') as f:
    for line in f:
        vals=line.rstrip('\n').split('\t')
        if vals[0]=='M':
            assert vals[1] not in headers
            headers[vals[1]]=vals[2]
        else:
            marker,node,name,mod,kind,flag,ts,bs=vals
            assert marker=='D' and int(node)==len(names)
            names.append(name);src.append(mod);kinds.append(kind);safe.append(flag)
            tt.append(array('I',map(int,ts.split())))
            bb.append(array('I',map(int,bs.split())))
idx={n:i for i,n in enumerate(names)}
N=len(names)
assert sorted(headers)==modules and len(idx)==N==tr['all_names']
assert not {'sorryAx','Lean.sorryAx','ofReduceNat','ofReduceBool','Lean.ofReduceBool','Lean.ofReduceNat'}&idx.keys()
assert {names[i] for i in range(N) if kinds[i]=='axiom'}==set(allowed)
assert not any(s not in ('safe','partial') for s in safe)
proj={i for i,m in enumerate(src) if m in headers}
assert len(proj)==tr['project_names']
partial={i for i in proj if safe[i]=='partial'}
assert len(partial)==59 and all(kinds[i]=='def' and names[i].endswith('._unsafe_rec') for i in partial)
counts=collections.Counter(src[i] for i in proj)
inc=[array('I') for _ in range(N)]
for i in range(N):
    for d in (tt[i],bb[i]):
        for j in d:
            inc[j].append(i)
assert all(safe[i]=='partial' for j in partial for i in inc[j])
repeated=collections.Counter()
alts=[]
with gzip.open(E/'duplicates.tsv.gz','rt',encoding='utf-8') as f:
    next(f)
    for line in f:
        mod,name,owner,kind,eq,body,selfRef,ts,bs,*deps=line.rstrip('\n').split('\t')
        i=idx[name];repeated[i]+=1
        assert kind==kinds[i]=='thm' and owner==src[i] and eq=='true' and selfRef==ts==bs=='false'
        if mod!=owner:counts[mod]+=1
        deps={idx[n] for n in deps if n}
        assert not deps&partial and i not in deps and idx[targets['S']] not in deps
        alts.append((i,deps))
assert len(repeated)==tr['repeated_names'] and min(repeated.values())>=2 and len(alts)==tr['repeated_occurrences']
assert sum(counts.values())==tr['project_occurrences']
head={r['module']:r for r in rows('environment-imports.tsv.gz') if r['module'] in headers}
assert set(head)==set(modules)
for m in modules:
    assert int(head[m]['declarations'])==counts[m] and head[m]['imports']==headers[m],m
assert not inc[idx[targets['S']]]
print('PASS raw module census',sum(counts.values()),'occurrences',len(proj),'names',len(alts),'duplicate proofs')
print('graph nodes',N,'type edges',sum(map(len,tt)),'body/constructor edges',sum(map(len,bb)))
# A path is a positive witness of dependence. Missing paths are certified by
# closure under every edge. Shortest distances satisfy the edge inequalities.
def distance_table(edges,start):
    depth=array('i',[-1])*N;parent=array('i',[-1])*N
    depth[start]=0;parent[start]=start
    queue=collections.deque([start])
    while queue:
        j=queue.popleft()
        for i in edges[j]:
            if depth[i]>=0:continue
            parent[i]=j;depth[i]=1+depth[j];queue.append(i)
    for i in range(N):
        p=parent[i]
        if i!=start and p>=0:assert (p in tt[i] or p in bb[i]) and depth[p]+1==depth[i]
        for j in (tt[i],bb[i]):
            for k in j:
                if depth[k]>=0:assert 0<=depth[i]<=depth[k]+1
    return parent,depth
paths=[distance_table(inc,idx[n]) for n in allowed]
trust=[{n for n,(pa,_) in zip(allowed,paths) if pa[i]!=-1} for i in range(N)]
for i,deps in alts:
    assert trust[i]==set().union(*(trust[j] for j in deps))
axlist={int(r['id']):r for r in rows('constant-trust.tsv.gz')}
lean={r['name']:r for r in rows('verified-axioms.tsv.gz')}
raw={r['name']:set(filter(None,r['axioms'].split(','))) for r in rows('lean-axioms.tsv.gz')}
solo={r['name']:set(filter(None,r['axioms'].split(','))) for r in rows('axiom-review/isolated.tsv')}
special={r['name']:r for r in rows('axiom-review/differences.tsv')}
assert len(special)==27 and set(solo)==set(special)|set(targets.values()) and len(solo)==36
assert raw.keys()==lean.keys() and set(special)=={n for n,v in raw.items() if v!=trust[idx[n]]}
assert {n for n in special if kinds[idx[n]]=='thm'}=={
 'EMClassification.Tod4.LocalPrimitiveCover.open_U','EMClassification.Tod4.LocalPrimitiveCover.mem_U'}
for n,entry in lean.items():
    assert raw[n]<=set(allowed)
    chosen=solo.get(n,raw[n])
    assert chosen==trust[idx[n]] and chosen==set(filter(None,entry['axioms'].split(',')))
    assert entry['collection']==('stock-isolated' if n in solo else 'stock-import')
    if n in special:
        assert not raw[n] and special[n]['importedCache']=='' and chosen==set(allowed)
        assert all(set(special[n][col].split(','))==chosen for col in ('freshRootModel','uncachedLean','reachability'))
witnesses=set()
for r in rows('axiom-review/witnesses.tsv'):
    name,ax=r['name'],r['axiom']
    seq=[idx[n] for n in r['path'].split(' → ')]
    assert seq[0]==idx[name] and seq[-1]==idx[ax] and len(seq)-1==int(r['edges'])
    assert all(v in tt[u] or v in bb[u] for u,v in zip(seq,seq[1:]))
    assert (name,ax) not in witnesses
    witnesses.add((name,ax))
assert witnesses=={(s,a) for s in special for a in allowed}
print('PASS 27 imported cache differences, 36 separate Lean results and 81 concrete axiom paths')
assert set(axlist)==proj and len(lean)==len(proj)
tally=collections.Counter()
for i in sorted(proj):
    data=axlist[i]
    assert (data['name'],data['kind'],data['module'])==(names[i],kinds[i],src[i])
    actual=set(filter(None,data['transitive'].split(',')))
    assert actual==trust[i]|({'!partial'} if i in partial else set()),i
    assert set(filter(None,lean[names[i]]['axioms'].split(',')))==trust[i]
    if kinds[i]=='thm':tally[data['transitive'] or 'none']+=1
assert tally==tr['proof_sets']
print('PASS proof dependency counts',dict(tally))
print('PASS shortest path depth bounds to axioms',{n:max(d) for n,(_,d) in zip(allowed,paths)})
s=io.StringIO()
s.write('id\tpropext\tClassical.choice\tQuot.sound\n')
for i in range(N):
    s.write(str(i)+'\t'+'\t'.join(str(p[i]) for p,_ in paths)+'\n')
content=s.getvalue().encode()
file=E/'axiom-parents.tsv.gz'
if args.record:
    with file.open('wb') as o,gzip.GzipFile(filename='',fileobj=o,mode='wb',compresslevel=6,mtime=0) as z:z.write(content)
with gzip.open(file,'rb') as f:assert f.read()==content
print('PASS stored axiom paths SHA256 (expanded)',hashlib.sha256(content).hexdigest())
union=set();old=set()
for tag,n in targets.items():
    root=idx[n];report=a['roots'][tag]
    assert root in proj and kinds[root]=='thm' and trust[root]==set(allowed)
    d=array('i',[-1])*N
    for row in rows(tag+'-predecessors.tsv.gz'):
        i,p,edge=int(row['id']),int(row['parent']),row['link']
        assert 0<=i<N and d[i]<0 and safe[i]=='safe'
        if p==-1:
            assert i==root and edge=='root'
            d[i]=0
        else:
            assert 0<=p<N and d[p]>=0
            expected=('T' if i in tt[p] else '')+('B' if i in bb[p] else '')
            assert expected and edge==expected
            d[i]=1+d[p]
    hit={i for i,v in enumerate(d) if v>=0}
    for i in hit:
        for vs in (tt[i],bb[i]):
            for j in vs:assert 0<=d[j]<=d[i]+1
    assert root in hit and len(hit)==report['terms']
    assert len(hit&proj)==report['project_terms']
    assert sum(kinds[i]=='thm' for i in hit&proj)==report['project_theorems']
    if tag=='P':assert {idx[targets[k]] for k in ('K','M','R','C')}<=hit
    if tag=='T':assert {idx[targets[k]] for k in ('K','E1','E2','C')}<=hit
    assert (idx[targets['S']] in hit)==(tag=='S')
    if tag in ('M','E1','E2'):old.update(hit)
    union.update(hit)
    print(tag,'terms',len(hit),'project',len(hit&proj),'max depth',max(d))
assert len(old)==117773 and len(union)==a['roots_union']
print('PASS positive and negative reachability for 9 roots and 3 standard axioms. Old union',len(old),'new union',len(union))
