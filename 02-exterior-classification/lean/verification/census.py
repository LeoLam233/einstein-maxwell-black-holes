#!/usr/bin/env python3
"""Cross-check independent verbose actions for full import, strict and extended replay.
Every actual add request is consumed once. Matching is insensitive to traversal order.
The kernel itself, not this count, checks the proof terms and the generated entries.
"""
from pathlib import Path
from collections import Counter
import sys,json,gzip,csv,hashlib
if not __debug__:raise RuntimeError('Do not enable -O')
if len(sys.argv)!=2:raise SystemExit('usage: python3 verification/census.py records')
E=Path(sys.argv[1])
D=E/'independent'
csv.field_size_limit(1<<26)
def read(p):return p.read_text(encoding='utf8')
def rows(n):
    path=E/n
    with (gzip.open if path.suffix=='.gz' else open)(path,'rt',encoding='utf8') as f:
        yield from csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE)
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def footprint(counter):
    h=hashlib.sha256()
    for k,v in sorted(counter.items()):
        h.update((str(v)+'\t'+k+'\n').encode())
    return h.hexdigest()
def operation(k,n):
    if k=='ctor' or k=='rec':return 'generated'
    if k=='ind':return 'inductDecl ['+n+']'
    if k=='quot':return 'quotDecl'
    return {'thm':'thmDecl ','def':'defnDecl ','opaque':'opaqueDecl ','axiom':'axiomDecl '}[k]+n
log=read(D/'import-census.log')
assert 'Exit status: 0' in log and 'PASS every merged name' in log
for n in ['ImportCensus.lean','census.sh']:
    assert digest(Path('verification')/n)+'  verification/'+n in log
base={r['module']:int(r['declarations']) for r in rows('environment-imports.tsv.gz')}
merged={r['module']:int(r['declarations']) for r in rows('obligations/expanded-graph.tsv.modules.gz')}
tests={p.stem for p in Path('verification/checks').glob('*.lean')}
assert len(base)==17923 and len(tests)==15 and merged.keys()-base.keys()==tests
assert all(merged[m]==v for m,v in base.items())
records=json.loads(read(E/'replay-summary.json'))
project=set(read(Path('verification/modules.txt')).splitlines())
expectedProject={r['name']:(r['module'],r['kind'],r['safety']) for r in rows('project-names.tsv.gz')}
supp={r['fullName']:(r['module'],r['kind']) for r in rows('obligations/additional-trust.tsv')}
assert len(project)==12264 and len(expectedProject)==82397 and len(supp)==257
assert sum(k=='ind' for m,k in supp.values())==1
strict={r['name'] for r in rows('whole.tsv.gz')}
extended={r['name'] for r in rows('independent/extended.tsv.gz')}
assert strict<=extended
wanted={k:Counter() for k in ('full','strict','extended')}
roles={k:Counter() for k in wanted}
def add(run,action):
    if action in ('member','generated'):
        roles[run][action]+=1
    else:
        wanted[run][action]+=1
        roles[run]['operation']+=1
raw=0
seen=set();safety=Counter();qnames=[];kinds=Counter()
for r in rows('independent/import-census.tsv.gz'):
    n,m,k,s,act=(r[x] for x in ('name','module','kind','safety','operation'))
    assert n not in seen and m in base and n not in supp,n
    seen.add(n)
    count=int(r['rawOccurrences'])
    assert count>0
    raw+=count
    assert s in ('safe','partial','unsafe')
    safety[s]+=1
    if m in project:assert expectedProject.pop(n)==(m,k,s)
    if s!='safe':
        assert n not in extended
        continue
    kinds[k]+=1
    if k!='ind':assert operation(k,n)==act,(n,act)
    elif act!='member':assert act.startswith('inductDecl ['+n) and act.endswith(']'),act
    if k=='quot':qnames.append(n)
    add('full',act)
    if n in strict:add('strict',act)
    if n in extended:add('extended',act)
assert not expectedProject and raw==sum(base.values())
assert set(qnames)=={'Quot','Quot.mk','Quot.lift','Quot.ind'}
assert strict<=seen and extended-seen==set(supp)
for n,(m,k) in supp.items():
    assert m in tests
    add('extended',operation(k,n))
summary={'module_count':len(base),'raw':raw,'merged':len(seen),'safety':dict(sorted(safety.items())),
    'kinds_of_safe_entries':dict(sorted(kinds.items())),'quotient_primitives':sorted(qnames)}
assert sum(roles['full'].values())==safety['safe'] and sum(roles['strict'].values())==len(strict)
assert sum(roles['extended'].values())==len(extended)
print('PASS complete import inventory',summary,flush=True)
del seen,extended,strict
for stage in ('full','strict','extended'):
    counter=wanted.pop(stage)
    stamp=footprint(counter)
    kinds=Counter()
    for act,amount in counter.items():kinds[act.split(' ',1)[0]]+=amount
    info=records['external_'+stage]
    assert kinds==info['by_kind'],(stage,kinds,info['by_kind'])
    assert sum(kinds.values())==info['additions']
    if stage=='full':assert f"predictedAdditions={sum(kinds.values())}" in log
    matches=0
    with gzip.open(D/(stage+'-replay.log.gz'),'rt',encoding='utf8') as z:
        for line in z:
            if not line.startswith('adding '):continue
            act=line.removeprefix('adding ').rstrip('\n')
            assert counter[act]>0,(stage,'extra or repeated',act)
            counter[act]-=1
            if not counter[act]:del counter[act]
            matches+=1
    assert not counter,(stage,len(counter),next(iter(counter),None))
    assert matches==roles[stage]['operation']
    print('PASS',stage,'all',matches,'operations matched with multiplicity. Additional names',dict(roles[stage]),stamp,flush=True)
    summary[stage]={'coverage':dict(sorted(roles[stage].items())),'additions':matches,'operation_multiset_sha256':stamp}
(D/'census-result.json').write_text(json.dumps(summary,sort_keys=True,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
print('PASS three complete action multisets, including every safe imported theorem. No unmatched additions.')

