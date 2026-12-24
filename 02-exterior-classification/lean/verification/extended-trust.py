#!/usr/bin/env python3
"""Check all names again after adding all test modules. Follow proof-body edges for the stated applications."""
from graph import Graph,gztext
from pathlib import Path
from collections import Counter,deque,defaultdict
import csv,sys,gzip,json,re
from array import array
if not __debug__:raise RuntimeError('Run without -O')
csv.field_size_limit(1<<26)
rec=Path(sys.argv[1]);o=rec/'obligations'
def rows(p):
    with gzip.open(p,'rt',encoding='utf-8') as f:yield from csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE)
def text(name):return (o/name).read_text()
g=Graph(o/'expanded-graph.tsv.gz')
mods=Path('verification/modules.txt').read_text().splitlines()
checks=sorted(Path('verification/checks').glob('*.lean'))
tests=[p.stem for p in checks]
marker=r"(?<![\w'])((?:sorry(?:Ax)?|admit(?:ted)?|axiom|unsafe|partial|extern|native_decide|run_cmd|run_tac|ofReduceBool|ofReduceNat|unsafeCast|lcProof|implemented_by|opaque|setEnv|modifyEnv|addDecl|elab|macro|initialize))(?![\w'])"
for src in checks:
    hits=re.findall(marker,src.read_text())
    assert not hits,(src,hits)
print('PASS supplementary source marker check for',len(checks),'mathematical modules')
assert len(g.imports)==12279 and set(g.imports)==set(mods+tests)
assert text('supplemented.txt').splitlines()==mods+tests
assert g.module_graph('Readback')==set(mods+tests)
assert g.module_graph('C30RPublishedAndActualSectionEndAcceptance')==set(mods)
assert 'indirection failures 0' in text('expanded-terms.log')
assert 'total occurrences with direct sorry 0' in text('expanded-occurrences.log')
assert 'PASS Lean.collectAxioms modules=12279' in text('expanded-collector.log')
standard=['propext','Classical.choice','Quot.sound']
n=len(g.names)
assert set(standard)=={g.names[i] for i in range(n) if g.kind[i]=='axiom'}
assert not set('sorryAx Lean.sorryAx ofReduceNat ofReduceBool Lean.ofReduceNat Lean.ofReduceBool'.split())&g.idx.keys()
assert not any(g.kind[i]=='axiom' for i in g.proj)
partial={i for i in g.proj if g.flag[i]!='safe'}
assert len(partial)==59 and all(g.flag[i]=='partial' and g.kind[i]=='def' and g.names[i].endswith('._unsafe_rec') for i in partial)
def enumerate_axioms(mask):
    return [a for j,a in enumerate(standard) if mask&(1<<j)]
bits=bytearray(n)
back=[array('I') for _ in range(n)]
for i in range(n):
    if g.kind[i]=='axiom':bits[i]=1<<standard.index(g.names[i])
    if g.flag[i]!='safe':bits[i]|=8
    for j in g.edge(i):back[j].append(i)
queue=deque(i for i,b in enumerate(bits) if b)
while queue:
    j=queue.popleft()
    for i in back[j]:
        if bits[j]&~bits[i]:
            bits[i]|=bits[j]
            queue.append(i)
assert not any(bits[i]&8 for i in g.proj-partial)
assert all((bits[i]|bits[j])==bits[i] for i in range(n) for j in g.edge(i))
compiled={}
original={r['name']:r for r in rows(rec/'lean-axioms.tsv.gz')}
verified={r['name']:r for r in rows(rec/'verified-axioms.tsv.gz')}
assert original.keys()==verified.keys()
cacheexceptions=set()
for r in rows(o/'expanded-axioms.tsv.gz'):
    i=g.idx[r['name']]
    assert i in g.proj and i not in compiled
    assert g.mod[i]==r['module'] and (g.kind[i]=='thm')==(r['theorem']=='true')
    nme=r['name']
    tested=verified.get(nme,r)
    assert set(enumerate_axioms(bits[i]))==set(filter(None,tested['axioms'].split(','))),nme
    if set(tested['axioms'].split(','))!=set(r['axioms'].split(',')):
        assert nme in original and tested['collection']=='stock-isolated' and not r['axioms']
        cacheexceptions.add(nme)
    compiled[i]=r
assert set(compiled)==g.proj
with (rec/'axiom-review/differences.tsv').open() as f:
    assert cacheexceptions=={r['name'] for r in csv.DictReader(f,delimiter='\t')}
print('PASS expanded import cache has exactly the same',len(cacheexceptions),'differences. New names have no discrepancies.')
for name,r in original.items():
    i=g.idx[name]
    assert compiled[i]['theorem']==r['theorem'] and set(compiled[i]['axioms'].split(','))==set(r['axioms'].split(',')),name
print('PASS no change in axiom sets for all',len(original),'original production names')
raw,unique,repeatcount=map(int,re.search(r'^total (\d+) unique (\d+) repeated names (\d+)',text('expanded-occurrences.log'),re.M).groups())
assert unique==len(g.proj)
duplicates=Counter()
with gzip.open(o/'expanded-copies.tsv.gz','rt',encoding='utf8') as f:
    next(f)
    for line in f:
        module,name,selection,kind,sameType,sameValue,selfRef,ts,vs,*deps=line.rstrip('\n').split('\t')
        i=g.idx[name]
        assert kind==g.kind[i]=='thm' and selection==g.mod[i] and sameType=='true'
        assert selfRef==ts==vs=='false' and name not in deps
        ax=0
        for d in deps:ax|=bits[g.idx[d]]
        assert not ax&~7 and ax==bits[i],(module,name,ax,bits[i])
        duplicates[name]+=1
assert len(duplicates)==repeatcount and all(k>1 for k in duplicates.values())
assert unique+sum(duplicates.values())-repeatcount==raw
print('PASS cross-checked extended collector and graph for',len(g.proj),'names,',raw,'raw entries,',sum(duplicates.values()),'repeated theorem entries')
new={i for i in g.proj if g.names[i] not in original}
assert all(g.mod[i] in tests for i in new) and not partial&new
num=Counter()
with (o/'additional-trust.tsv').open('w') as f:
    f.write('module\tfullName\tkind\tselectionLine\taxioms\n')
    for i in sorted(new,key=lambda i:(g.mod[i],g.names[i])):
        name=g.names[i]
        f.write('\t'.join([g.mod[i],name,g.kind[i],compiled[i]['selectionLine'],','.join(enumerate_axioms(bits[i]))])+'\n')
        if g.kind[i]=='thm':num[g.mod[i]]+=1
assert set(num)==set(tests)
print('Additional declarations',len(new),'additional theorem names',sum(num.values()),'by module',dict(num))
# A path here uses a proof or definition body at EVERY step. It may not pass
# through a type-only link, an import, or an inductive-constructor link.
A=dict(l.split('\t') for l in Path('verification/targets.tsv').read_text().splitlines())
ns='EMClassification.ReleaseTests.'
testsNs={'Scheck':'EMClassification.Tod4.checked_physical_shoulder',
         'J':'EMClassification.Tod4.audit_joint_from_original','J1':'EMClassification.Tod4.audit_one_elimination'}
for k in ('realize_dyonic_parameters','realize_distinct_centres','from_literal_data','from_geometric_data','forward_expanded',
          'both_descriptions','reverse_with_readback','realize_and_recheck','complete_readback','GeometricData.reduce',
          'GeometricData.select_original','GeometricData.maximal_list','GeometricData.meets_implies_inside'):
    testsNs[k]=ns+k
A.update(testsNs)
seen={}
def via_bodies(name):
    root=g.idx[A[name]]
    result={root:-1};todo=deque([root])
    while todo:
        i=todo.popleft()
        if g.kind[i] not in ('thm','def','opaque'):continue
        for j in g.pf[i]:
            if j not in result:
                result[j]=i;todo.append(j)
    return result
goals={
 'Scheck':['S'],
 'forward_expanded':['P','M','K','C'],
 'reverse_with_readback':['P','R','K'],
 'both_descriptions':['K','C'],
 'realize_dyonic_parameters':['reverse_with_readback','realize_and_recheck'],
 'realize_distinct_centres':['reverse_with_readback','realize_and_recheck'],
 'realize_and_recheck':['complete_readback'],
 'complete_readback':['P','T','J','J1','E2','E1'],
 'from_literal_data':['GeometricData.reduce','GeometricData.select_original','GeometricData.maximal_list',
                      'GeometricData.meets_implies_inside','both_descriptions','complete_readback','P','T','K','R','J1'],
 'from_geometric_data':['P','T','K'],
 'P':['M','C','K','R'],'T':['E1','E2','C','K'],'K':['C'],'R':['K']}
with (o/'body-only-paths.tsv').open('w') as f:
    f.write('from\tto\tedges\tbodyPath\n')
    for src,dests in goals.items():
        tree=via_bodies(src)
        for dst in dests:
            end=g.idx[A[dst]]
            assert end in tree,(src,dst,'unreachable')
            path=g.route(tree,end)
            assert len(path)>=2 and all(j in g.pf[i] for i,j in zip(path,path[1:]))
            f.write(f'{src}\t{dst}\t{len(path)-1}\t'+' → '.join(g.names[k] for k in path)+'\n')
print('PASS',sum(map(len,goals.values())),'proof-body routes including both model families, raw input, common data, P, T, K and the repaired theorem')
print('PASS all supplementary mathematical declarations and all production declarations within the three-axiom bound.')

