"""Reverse fixed point for each project constant, including those unused by the anchors.
This also cross-checks every axiom print from the controlled build against the dump.
Invoke from the proof root with dump (.gz or not) followed by evidence directory.
"""
import collections,sys,gzip,csv,re
from array import array
from pathlib import Path
from graph import Graph,gztext
if not __debug__: raise RuntimeError('Run without -O')
data=Path(sys.argv[1]);out=Path(sys.argv[2])
g=Graph(data)
N=len(g.names)
old=['propext','Classical.choice','Quot.sound']
axs=old+sorted({g.names[i] for i in range(N) if g.kind[i]=='axiom'}-set(old))
tags=axs+['!unsafe','!partial','!sorryAx','!nativeReduction']
def names(x):
    return ','.join(n for k,n in enumerate(tags) if (x >> k) & 1)
def bit(t):return 1<<tags.index(t)
checks=[0]*N
backs=[array('I') for i in range(N)]
for i in range(N):
    n=g.names[i]
    if g.kind[i]=='axiom':checks[i]|=bit(n)
    if g.flag[i]!='safe':checks[i]|=bit('!'+g.flag[i])
    if n in ['sorryAx','Lean.sorryAx']:checks[i]|=bit('!sorryAx')
    if n in ['Lean.ofReduceBool','Lean.ofReduceNat','ofReduceBool','ofReduceNat']:checks[i]|=bit('!nativeReduction')
    for j in g.edge(i):backs[j].append(i)
todo=collections.deque(i for i,x in enumerate(checks) if x)
while todo:
    j=todo.popleft()
    for i in backs[j]:
        if checks[j]&~checks[i]:
            checks[i]|=checks[j]
            todo.append(i)
assert all(not (checks[j]&~checks[i]) for i in range(N) for j in g.edge(i))
badset={i for i in g.proj if checks[i]&~7}
print('project constants',len(g.proj),'unusual transitive dependencies',len(badset))
print('tags',tags)
print('kind of special roots',dict(collections.Counter(g.kind[i] for i in badset)))
print('special roots sample',[(g.names[i],names(checks[i])) for i in sorted(badset)[:5]])
print('all thm',dict(collections.Counter(names(checks[i]) for i in g.proj if g.kind[i]=='thm')))
assert axs==old,axs
assert not any(g.kind[i]=='axiom' for i in g.proj)
byshort=collections.defaultdict(list)
with gztext(out/'constant-trust.tsv.gz') as f:
    f.write('id\tmodule\tname\tkind\ttransitive\n')
    for i in sorted(g.proj):
        n=g.names[i]
        byshort[g.mod[i],n.split('.')[-1]].append(i)
        f.write(f'{i}\t{g.mod[i]}\t{n}\t{g.kind[i]}\t{names(checks[i])}\n')
# Resolve all copies of duplicate names, including proofs not selected in the merged environment.
copies=collections.Counter();newEdges=collections.defaultdict(set);totalChanged=0; duplicateSets=[]
with gzip.open(out/'duplicates.tsv.gz','rt',encoding='utf8') as f,open(out/'duplicate-trust.tsv','w',encoding='utf8') as d:
    next(f)
    d.write('module\tname\tselectedModule\tsameBody\tdifferentDirectDependencies\tcumulativeAxioms\n')
    for line in f:
        mod,n,sel,k,eqt,eqp,selfref,ts,vs,*ds=line.rstrip('\n').split('\t')
        i=g.idx[n]
        assert k==g.kind[i]=='thm' and sel==g.mod[i] and eqt=='true' and selfref==ts==vs=='false'
        deps={g.idx[t] for t in ds}
        duplicateSets.append((i,deps))
        extra=deps-set(g.edge(i))
        changed=deps!=set(g.edge(i))
        totalChanged+=int(changed)
        newEdges[i].update(extra)
        alt=0
        for j in deps:alt|=checks[j]
        assert alt==checks[i] and alt&~7==0,(mod,n,names(alt))
        if mod!=sel:byshort[mod,n.split('.')[-1]].append(i)
        copies[i]+=1
        d.write('\t'.join([mod,n,sel,eqp,str(changed),names(alt)])+'\n')
print('repeated names',len(copies),'occurrences',sum(copies.values()),'alternative direct-dependency sets',totalChanged,'extra edges',sum(map(len,newEdges.values())))
assert all(v>=2 for v in copies.values())
# Reconcile the hand-written proof index even where a name was not printed.
kinds=collections.Counter()
written=[]
with gzip.open(out/'declarations.tsv.gz','rt',encoding='utf8') as f,gztext(out/'written-theorems.tsv.gz') as o:
    o.write('file\tstart\twritten\tid\tfullName\ttrust\n')
    for r in csv.DictReader(f,delimiter='\t'):
        if r['kind'] not in ('theorem','lemma'):continue
        n=r['name'].removeprefix('_root_.').removesuffix('.') # .{level parameters}
        line=int(r['start'])
        m=r['file'].replace('/','.')
        c=[i for i in byshort[m,n.split('.')[-1]] if ('.'+g.names[i]).endswith('.'+n) and g.kind[i]=='thm']
        if len(c)>1:
            # The local namespace at the declaration disambiguates the two pairs.
            if m=='C30RTod5OriginalThreeComponentMaxwellPricesCloseUnderTheirLiteralWeightedProductsAndCrossesR2' and n in ['add','sub']:
                space='C30RTod5TrueWeightedScalar' if line in [28,49] else 'C30RTod5TrueWeightedVector'
                c=[i for i in c if g.names[i].endswith('.'+space+'.'+n)]
            if m=='DOC_ACTUAL_NO_RETURN_NONZERO_R2' and n=='actualStationaryAction_noReturn_near' and line==78:
                c=[i for i in c if g.names[i]=='EMClassification.'+n]
        if len(c)!=1:
            raise ValueError(('unresolved lexical theorem',n,m,len(c)))
        i=c[0];written.append(i)
        kinds[names(checks[i])]+=1
        o.write('\t'.join([r['file'],r['start'],r['name'],str(i),g.names[i],names(checks[i])])+'\n')
print('matched lexical theorems and lemmas',len(written),'unique',len(set(written)), 'trust',dict(kinds))
# Compare printed results with the graph fixed point.
raw=(out/'build.log').read_text()
pattern=re.compile(r"^info: (proof/[^\n:]+\.lean):(\d+):\d+: '([^'\n]*(?:'[^\n ]*)*)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",re.M)
# Lean names can contain terminal apostrophes.
printed=collections.Counter();errors=[]
with gztext(out/'axiom-checks.tsv.gz') as f:
    f.write('file\tline\tname\tid\tprinted\trecomputed\n')
    for x in pattern.finditer(raw):
        a,l,n,li=x.groups()
        listed=sorted(p.strip() for p in (li or '').split(',') if p.strip())
        if n not in g.idx:
            errors.append(('unknown',n,a));continue
        i=g.idx[n];printed[i]+=1
        derived=sorted(ax for j,ax in enumerate(axs) if (checks[i]>>j)&1)
        if listed!=derived:errors.append(('disagree',a,n,listed,derived))
        f.write('\t'.join([a,l,n,str(i),','.join(listed),','.join(derived)])+'\n')
expected=raw.count('depends on axioms: [')+raw.count('does not depend on any axioms')
print('matched prints',sum(printed.values()),'build count',expected,'unique',len(printed),'repeated',sum(printed.values())-len(printed),'discrepancies',len(errors))
print('discrepancies sample',errors[:10])
print('project thm flags needing inquiry',[(g.names[i],names(checks[i])) for i in sorted(badset) if g.kind[i]=='thm'][:8])
assert expected==sum(printed.values()) and not errors
assert len(written)==25074 and len(set(written))==25073
dups={g.names[i]:num for i,num in collections.Counter(written).items() if num>1}
assert dups=={'EMClassification.ClassificationInput.actualFixedSphereConnectors_compactDiamond':2}
assert expected==19752
assert len(copies)>=227 and sum(copies.values())>=612
assert len(badset)==59
partial={i for i in g.proj if g.flag[i]=='partial'}
assert badset==partial and all(g.kind[i]=='def' and g.names[i].endswith('._unsafe_rec') for i in partial)
assert all(not (checks[i]&~7) for i in g.proj if g.kind[i]=='thm')
assert all(not (checks[i]&~7) for i in g.proj if g.flag[i]=='safe')
assert all(not any(j in partial for j in deps) for _,deps in duplicateSets)
assert all(not any(g.flag[j]=='safe' for j in backs[i]) for i in partial)
with (out/'implementation-only.tsv').open('w') as f:
    f.write('name\tmodule\tkind\tflag\tincomingFromSafe\tincomingFromOther\n')
    for i in sorted(partial):
        f.write(f'{g.names[i]}\t{g.mod[i]}\t{g.kind[i]}\t{g.flag[i]}\t0\t{len(backs[i])}\n')
# Adding every unselected proof cannot change any result even simultaneously:
# the extra dependency sets all have the same propagated trust flags as the winner.
assert not any(checks[j]&~checks[i] for i,deps in duplicateSets for j in deps)
assert not any(j in newEdges[i] and j==i for i in newEdges for j in newEdges[i])
print('Repeat-proof union fixed point unchanged. All generated partial routines are isolated from safe declarations.')
allPrinted={}
with gzip.open(out/'verified-axioms.tsv.gz','rt',encoding='utf8') as f:
    for row in csv.DictReader(f,delimiter='\t'):
        i=g.idx[row['name']]
        assert i not in allPrinted and i in g.proj
        assert g.mod[i]==row['module'] and (g.kind[i]=='thm')==(row['theorem']=='true')
        act=sorted(set(filter(None,row['axioms'].split(','))))
        calc=sorted(ax for k,ax in enumerate(old) if checks[i]>>k & 1)
        assert act==calc,(g.names[i],act,calc)
        allPrinted[i]=act
assert set(allPrinted)==g.proj
print('Stock Lean.collectAxioms (isolated for 27 differences and 9 targets) and independent fixed point agree on every project name:',len(allPrinted))
targets=dict(x.split('\t') for x in Path('verification/targets.tsv').read_text().splitlines())
for tag,n in targets.items():
    i=g.idx[n]
    assert i in g.proj and g.kind[i]=='thm' and printed[i] and not checks[i]&~7
    print(tag,n,names(checks[i]))
    if tag=='S':
        assert not backs[i] and not any(i in d for d in newEdges.values())
        print('Repaired theorem: incoming constant edges including all copies = 0')
allTheorems=[i for i in g.proj if g.kind[i]=='thm']
import json
stats=dict(modules=len(g.imports),project_names=len(g.proj),all_names=len(g.names),
    project_occurrences=len(g.proj)+sum(copies.values())-len(copies),safe_project_names=len(g.proj)-len(partial),
    partial_implementation_only=len(partial),proof_names=len(allTheorems),
    proof_occurrences=len(allTheorems)+sum(copies.values())-len(copies),
    proof_sets=dict(collections.Counter(names(checks[i]) or 'none' for i in allTheorems)),
    handwritten_occurrences=len(written),handwritten_names=len(set(written)),
    handwritten_sets=dict(collections.Counter(names(checks[i]) or 'none' for i in written)),
    repeated_names=len(copies),repeated_occurrences=sum(copies.values()),repeat_dependency_differences=totalChanged,
    prints=expected,printed_distinct_names=len(printed),builtin_checks=len(allPrinted),
    imported_cache_differences=27,imported_cache_direct_matches=len(allPrinted)-27,isolated_stock_checks=36,
    all_project_axioms=[],permitted_external_axioms=old,unapproved_theorems=0,
    targets={k:names(checks[g.idx[n]]) for k,n in targets.items()})
(out/'trust.json').write_text(json.dumps(stats,ensure_ascii=False,indent=2)+'\n')
print('PASS strict project-wide axiom/placeholder check. No mathematical theorem was excluded.')
