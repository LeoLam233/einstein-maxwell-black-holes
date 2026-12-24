#!/usr/bin/env python3
"""Reconcile registration, raw alternatives and the merged kernel term by name.
All comparisons are within a single version. A separate proof-identity table
compares corresponding raw declarations across the two versions.
"""
from pathlib import Path
import csv,sys,gzip,hashlib,json,re,itertools,collections
from graph import Graph
if not __debug__:raise RuntimeError('Use normal Python without -O')
assert len(sys.argv)==2
csv.field_size_limit(1<<26)
E=Path(sys.argv[1])
O=E/'duplicate-origins'
def read(p):return p.read_text(encoding='utf8')
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def rows(p):
    with (gzip.open if p.suffix=='.gz' else open)(p,'rt',encoding='utf8') as f:
        yield from csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE)
def out(p,header):
    f=(O/p).open('w',encoding='utf8',newline='')
    f.write(header+'\n')
    return f
def emit(f,*values):
    f.write('\t'.join(map(str,values))+'\n')
def output(field):
    return ' '.join(sorted(field)) if field else '-'
A=dict(l.split('\t') for l in read(Path('verification/targets.tsv')).splitlines())
basis={'propext','Classical.choice','Quot.sound'}
one='EMClassification.ClassificationInput.actualFixedSphereConnectors_compactDiamond'
first='DOC_ACTUAL_FIXED_SPHERE_CONNECTOR_WINDOW'
last='DOC_ACTUAL_FIRST_ARRIVAL_WINDOW'
obj={r['module']:r['sha256'] for r in rows(E/'objects.tsv')}
log=read(O/'binders.log')
for n in [first,last]:
    assert obj[n]+'  .lake/build/lib/lean/'+n+'.olean' in log
    assert sha(Path('proof',n+'.lean'))+'  proof/'+n+'.lean' in log
for n in ['DuplicateBinders.lean','duplicate-binders.sh']:
    assert sha(Path('verification',n))+'  verification/'+n in log
assert sha(O/'leaf-differences.txt') in log
lines=read(O/'leaf-differences.txt').splitlines()
assert lines[0]=='Declaration '+one and lines[-1].startswith('PASS both explicit')
assert len(lines)==15
leaves=collections.Counter()
for line in lines[1:-1]:
    tag,path,a,arr,b=line.split()
    assert tag=='binder' and arr=='=>' and ('._@.'+first+'.') in a
    assert a.replace(first,last)==b
    leaves[path.split('.')[0]]+=1
assert leaves=={'type':6,'proof':7}
print('PASS two explicit source occurrences: 6 type and 7 body binder names differ by module only.')
def analyze(run):
    prod=run=='production'
    heading='production' if prod else 'expanded'
    tables=['kernel-dependencies.tsv.gz','environment-imports.tsv.gz','duplicates.tsv.gz'] if prod else [
        'obligations/expanded-graph.tsv.gz','obligations/expanded-graph.tsv.modules.gz','obligations/expanded-copies.tsv.gz']
    graph,mfile,dfile=[E/n for n in tables]
    modules=[r['module'] for r in rows(mfile)]
    g=Graph(graph)
    obs=read(O/(run+'.log'))
    for n in ['DuplicateOrigins.lean','duplicate-origins.sh']:
        assert sha(Path('verification',n))+'  verification/'+n in obs
    assert 'Exit status: 0' in obs and 'PASS module index' in obs
    assert 'ee364e4788ce0560c87f621eeb3c4c3dfec62e8db4e15e099fd80e6adc533b86' in obs
    raw={}
    with gzip.open(dfile,'rt',encoding='utf8') as f:
        next(f)
        for line in f:
            m,n,owner,k,eqt,eqp,selfref,ts,vs,*ds=line.rstrip('\n').split('\t')
            assert k=='thm' and eqt=='true' and selfref==ts==vs=='false'
            assert (m,n) not in raw
            raw[m,n]=(owner,eqp,set(ds))
    seq=collections.defaultdict(list)
    for r in rows(O/(run+'.tsv')):
        seq[r['name']].append(r)
    assert len(seq)==(227 if prod else 229) and len(raw)==(612 if prod else 616)
    assert len(raw)==sum(len(q) for q in seq.values())
    assert set(raw)=={(r['module'],n) for n,rs in seq.items() for r in rs}
    mixed=set()
    diff=[];renamed=set();discrepancy=0
    changed=collections.defaultdict(dict)
    for n,group in seq.items():
        owner=group[0]['module']
        merged=group[-1]['module']
        i=g.idx[n]
        assert g.mod[i]==owner and g.kind[i]=='thm' and group[-1]['binderProof']=='true'
        assert [int(r['rank']) for r in group]==list(range(1,len(group)+1))
        order=[int(r['importIndex']) for r in group]
        assert order==sorted(set(order))
        deps={g.names[j] for j in g.edge(i)}
        assert deps==raw[merged,n][2]
        for r in group:
            m=r['module']
            own,eqp,alt=raw[m,n]
            assert modules[int(r['importIndex'])]==m
            assert r['owner']==owner==own and r['lastModule']==merged
            assert int(r['copies'])==len(group) and r['sameProof']==eqp and r['sameType']=='true'
            assert r['mergedProofHash64']==group[-1]['proofHash64']
            assert r['mergedTypeHash64']==r['typeHash64']==group[-1]['typeHash64']
            if eqp=='true':
                assert alt==deps and r['proofHash64']==r['mergedProofHash64']
                if r['binderProof']=='false' or r['binderType']=='false':
                    assert r['binderProof']==r['binderType']=='false'
                    assert n==one and m==first and merged==last
                    renamed.add((n,m))
            else:
                mixed.add(n)
                assert r['binderProof']=='false' and r['binderType']=='true'
                if owner==m:discrepancy+=1
                assert len(alt-deps)==len(deps-alt)==1 and n.endswith('.eq_def')
                add,drop=next(iter(alt-deps)),next(iter(deps-alt))
                assert add=='_private.'+m+'.0.'+n[:-7]+'.match_1.splitter',add
                assert drop=='_private.'+merged+'.0.'+n[:-7]+'.match_1.splitter',drop
                assert g.mod[g.idx[add]]==m and g.mod[g.idx[drop]]==merged
                diff.append((n,owner,merged,m,add,drop))
                changed[i][m]={g.idx[j] for j in alt}
    assert discrepancy==len(mixed)==3 and len(diff)==4 and renamed=={(one,first)}
    with out(run+'-differences.tsv','name\tattributedModule\tmergedProofFrom\tcopyModule\tcopyOnly\tmergedOnly') as f:
        for items in diff:emit(f,*items)
    print('PASS',heading,'names',len(seq),'copies',len(raw),'proof differences',len(diff),
          'attribution differs from value for',len(mixed),'generated names. All direct differences are local match splitters.')
    if prod:
        # The operationally chosen term is identified by the actual loaded table,
        # not by the first module returned for the name.
        winner={r['name']:r for r in rows(E/'whole.tsv.gz') if r['name'] in seq}
        assert set(winner)==set(seq)
        for n,group in seq.items():
            assert winner[n]['typeHash64']==group[-1]['mergedTypeHash64']
            assert winner[n]['valueHash64']==group[-1]['mergedProofHash64']
        links=sensitivity(g,changed,seq)
    else:links=None
    return dict(names=len(seq),copies=len(raw),different_proofs=len(diff),different_owners=discrepancy,
                changed_names=sorted(mixed),binder_only=one),links,diff
def sensitivity(g,changed,seq):
    # Vary the three outgoing dependency sets. Work in the recorded graph,
    # without changing a proof or making a claim about replay in a different order.
    def explore(root,replaced):
        start=g.idx[root];q=[start];seen={start}
        for i in q:
            deps=replaced[i] if i in replaced else g.edge(i)
            for j in deps:
                if j not in seen:
                    seen.add(j);q.append(j)
        assert all(g.flag[j]=='safe' for j in seen)
        assert {g.names[j] for j in seen if g.kind[j]=='axiom'}==basis
        return seen
    expected=json.loads(read(E/'anchors.json'))['roots']
    ids=sorted(changed)
    options=[[(r['module'],changed[i].get(r['module'])) for r in seq[g.names[i]]] for i in ids]
    assert [len(x) for x in options]==[3,2,2] or sorted(len(x) for x in options)==[2,2,3]
    summary={}
    with out('reachability.tsv','target\toption\tmodulesById\treachable\tadditions\tomissions\taxioms') as f:
        for tag,name in A.items():
            actual=explore(name,{})
            assert len(actual)==expected[tag]['terms']
            # Memoize outcomes whenever all the outgoing edges of visited
            # alternative names are identical. Unvisited choices cannot affect reachability.
            prior=[];affected=set()
            for ordinal,combo in enumerate(itertools.product(*options),1):
                repl={i:v for i,(_,v) in zip(ids,combo) if v is not None}
                hit=None
                for prev,known in prior:
                    if all(repl.get(i)==prev.get(i) for i in ids if i in known):
                        hit=known;break
                if hit is None:
                    hit=explore(name,repl) if repl else actual
                    prior.append((repl,hit))
                affected.update(set(ids)&hit)
                assert all(g.idx[x] in hit for x in basis)
                emit(f,tag,ordinal,' '.join(str(i)+'='+m for i,(m,_) in zip(ids,combo)),len(hit),
                     output(g.names[i] for i in hit-actual),output(g.names[i] for i in actual-hit),','.join(sorted(basis)))
            assert ordinal==12
            summary[tag]=sorted(g.names[i] for i in affected)
    assert {k for k,v in summary.items() if v}=={'M','E2','P','T'}
    assert all(x.endswith('.actualGraphIteratedAxisDerivative.eq_def') for arr in summary.values() for x in arr)
    print('PASS 9 target graphs x 12 combinations of alternative direct references. Each reaches exactly the same three standard axioms.')
    return summary
prod,reachable,diffs=analyze('production')
extended,_,extra=analyze('expanded')
assert sorted(diffs)==sorted(extra)
summary=dict(production=prod,expanded=extended,explicit_binder_differences=dict(leaves),alternative_reach=reachable)
(O/'summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2,sort_keys=True)+'\n')
print('PASS independent reconciliation of module attribution, actual values and proof-copy dependencies.')
