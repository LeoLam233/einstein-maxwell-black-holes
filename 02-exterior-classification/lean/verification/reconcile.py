#!/usr/bin/env python3
"""Validate all replay scope equalities against the recorded module and declaration inventories."""
from pathlib import Path as P
import hashlib,sys,csv,gzip,re,json,collections
from graph import Graph,gztext
if not __debug__: raise RuntimeError('Run without -O')
out=P(sys.argv[1])
d=out/'independent'
tr=json.loads((out/'trust.json').read_text())
anchors=json.loads((out/'anchors.json').read_text())
mods=P('verification/modules.txt').read_text().splitlines()
targets=dict(line.split('\t') for line in P('verification/targets.tsv').read_text().splitlines())
g=Graph(out/'kernel-dependencies.tsv.gz')
assert len(mods)==len(g.imports)==tr['modules']
assert len(g.proj)==tr['project_names']
assert all(tr['targets'][k].split(',')==['propext','Classical.choice','Quot.sound'] for k in targets)
def getrows(path):
    with gzip.open(path,'rt',encoding='utf8') as f:
        yield from csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE)
def unzippedsha(f):
    with gzip.open(f,'rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()
def read(f):return f.read_text(encoding='utf8')
def log(f):
    s=read(f)
    assert 'Exit status: 0' in s,f
    assert not re.search('(?m)^error:|uncaught exception|unhandled exception|panic at',s,re.I),f
    return s
assert re.search(r'(?m)^status 0$',read(out/'run.log'))
log(out/'build.log');log(out/'kernel.log')
full=log(out/'whole-project.log')
strict=log(out/'strict-endpoints.log')
more=log(out/'obligations/strict-replay.log')
occ=log(out/'occurrences.log')
assert re.search(r'(?m)^total occurrences with direct sorry 0$',occ)
raw,unique,dups=map(int,re.search(r'^total (\d+) unique (\d+) repeated names (\d+)',occ,re.M).groups())
assert (raw,unique,dups)==(tr['project_occurrences'],tr['project_names'],tr['repeated_names'])
assert int(re.search(r'under fresh names (\d+)',occ)[1])==tr['repeated_occurrences']
for k,n in targets.items():
    assert ('verified '+n+'\n') in strict and ('verified '+n+'\n') in more
    assert ('PASS' in full) and tr['targets'][k]
    assert n in read(out/'build.log')
assert all('allowed axiom '+a in full for a in tr['permitted_external_axioms'])
chosen=int(re.search(r'OK (\d+) selected constants accounted',strict)[1])
extras=int(re.search(r'OK (\d+) selected constants accounted',more)[1])
assert chosen>=anchors['roots_union'] and extras>=chosen
checks=re.findall(r'^additional module (\S+) theorem occurrences=(\d+)$',more,re.M)
assert set(n for n,t in checks)=={x.stem for x in P('verification/checks').glob('*.lean')}
assert len(checks)==15
for n,_ in checks:
    s=read(out/'obligations'/(n+'.log'))
    assert 'PASS '+n+'\n' in s and 'sorryAx' not in s and 'error:' not in s and 'replaying '+n in s
    with (P('verification/checks')/(n+'.lean')).open('rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest() in s
assert read(out/'obligations/recombine.log').count('PASS reassembled')==2
print('PASS strict root scope',chosen,'vs independent graph',anchors['roots_union'],'supplemented scope',extras)
print('Additional modules',len(checks),'theorem occurrences',sum(int(i) for n,i in checks))
# Check that both engines returned the same complete sequence of names and fingerprints.
x=unzippedsha(out/'whole.tsv.gz')
assert x==unzippedsha(d/'independent.tsv.gz')
proj={g.names[i] for i in g.proj if g.flag[i]=='safe'}
proof={g.names[i] for i in g.proj if g.kind[i]=='thm'}
partial={g.names[i] for i in g.proj if g.flag[i]=='partial'}
whole=set();project=set();thms=set()
for row in getrows(out/'whole.tsv.gz'):
    n=row['name']
    assert n not in whole
    whole.add(n)
    if row['project']=='true':
        project.add(n)
        if row['theorem']=='true':
            thms.add(n)
            assert row['valueHash64']!='-'
assert not (whole&partial) and thms==proof and project==proj
assert len(whole)==int(re.search(r'replaying (\d+) distinct declarations',full)[1])
assert len(thms)==tr['proof_names'] and len(project)==tr['safe_project_names']
assert 'sorryAx' not in whole
assert all(n in whole for n in tr['permitted_external_axioms'])
missing=[]
for i in g.proj:
    if g.flag[i]=='safe':
        missing.extend(g.names[j] for j in g.edge(i) if g.names[j] not in whole)
assert not missing
print('PASS identical strict replay records',x,'terms',len(whole),'project safe',len(project),'theorems',len(thms))
# Reconcile verbose additions by the independent implemention with the kernel proof index.
def additions(file,strict_run,expanded=False):
    summary=collections.Counter()
    proofAdded=collections.Counter()
    projectAdded=set();axs=set();reported=0;copies=0;ok=False
    with gzip.open(file,'rt',encoding='utf8',errors='strict') as f:
        for l in f:
            if l.startswith('adding '):
                cmd=l.rstrip('\n').split(' ',2)
                kind=cmd[1];summary[kind]+=1
                if len(cmd)<3:continue
                n=cmd[2]
                if kind=='thmDecl' and n in proof: proofAdded[n]+=1
                if kind=='axiomDecl':axs.add(n)
                if n in proj:projectAdded.add(n)
                if kind=='inductDecl':
                    projectAdded.update(i for i in n.strip('[]').split(', ') if i in proj)
            elif (m:=re.fullmatch(r'checked (\d+) declarations',l.strip())):reported=int(m[1])
            elif (m:=re.match(r'Lean4Lean independently checked (\d+) additions',l)):reported=int(m[1])
            elif (m:=re.search(r'copies=(\d+)',l)):copies=int(m[1])
            elif 'Exit status: 0' in l:ok=True
    assert ok and reported==sum(summary.values()),(file,summary,reported)
    assert set(proofAdded)==proof and all(v==1 for v in proofAdded.values()),(file,len(proofAdded),len(proof))
    expected={g.names[i] for i in g.proj if g.flag[i]=='safe' and g.kind[i] in ('thm','def','opaque','ind')}
    assert not expected-projectAdded,list(expected-projectAdded)[:4]
    if strict_run:
        assert axs==set(tr['permitted_external_axioms']) and copies>=tr['repeated_occurrences']
        if not expanded:assert copies==tr['repeated_occurrences']
    print(file.name,'additions',reported,dict(summary),'project theorems',len(proofAdded),'repeated proofs separately sent',copies)
    return dict(additions=reported,by_kind=summary,individual_project_theorems=len(proofAdded),rechecked_copies=copies,declared_axioms=sorted(axs))
ext=additions(d/'full-replay.log.gz',False)
tight=additions(d/'strict-replay.log.gz',True)
extended=additions(d/'extended-replay.log.gz',True,True)
testmodules={n for n,c in checks}
assert (d/'extended.txt').read_text().splitlines()==mods+sorted(testmodules)
assert 'PASS extended driver build' in read(d/'extended-build.log')
with gzip.open(d/'extended-replay.log.gz','rt',encoding='utf-8') as f:
    inventories={};combined=0;extProofs=set()
    for line in f:
        if line.startswith('inventory '):
            _,mod,ct=line.strip().split()
            assert mod not in inventories
            inventories[mod]=int(ct)
        if line.startswith('adding thmDecl '):
            extProofs.add(line.removeprefix('adding thmDecl ').rstrip('\n'))
        if line.startswith('modules='):
            fields={k:int(v) for k,v in (s.split('=') for s in line.split())}
            assert fields['modules']==12279
            combined=fields['theoremOccurrences']
assert set(inventories)==set(mods)|testmodules and sum(inventories[m] for m in mods)==raw
assert combined==sum(int(c) for n,c in checks)+tr['proof_occurrences']
est={};ep=set();eh=set()
for row in getrows(d/'extended.tsv.gz'):
    n=row['name']
    assert n not in est
    est[n]=(row['typeHash64'],row['valueHash64'])
    if row['project']=='true':
        ep.add(n)
        if row['theorem']=='true':eh.add(n)
assert proj<=ep and proof<=eh<=extProofs and whole<=set(est)
assert len(ep)==fields['safe'] and len(eh)==fields['theoremNames']
assert not ('sorryAx' in est or set(est)&partial)
swapped=[]
for row in getrows(out/'whole.tsv.gz'):
    n=row['name']
    assert est[n][0]==row['typeHash64']
    if est[n][1]!=row['valueHash64']:swapped.append(n)
if swapped:
    # A different import order may select another already checked duplicate.
    with gzip.open(out/'duplicates.tsv.gz','rt') as f: dupText=f.read()
    assert all(n in dupText for n in swapped)
print('PASS extended independent replay',len(est),'terms',len(ep),'safe names',len(eh),'theorem names, different selected bodies',len(swapped))
extended.update(terms=len(est),safe_names=len(ep),theorems=len(eh),raw_proofs=combined,
                additional_modules=len(testmodules),different_selected_bodies=swapped)
for label,table in [('production',d/'independent.tsv.gz'),('expanded',d/'extended.tsv.gz')]:
    meta=out/'duplicate-origins'/(label+'.tsv')
    with meta.open(encoding='utf8') as f:
        copies=list(csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE))
    actual={r['name']:(r['mergedTypeHash64'],r['mergedProofHash64']) for r in copies}
    assert len(copies)==(612 if label=='production' else 616)
    assert len(actual)==(227 if label=='production' else 229)
    assert actual=={r['name']:(r['typeHash64'],r['valueHash64']) for r in getrows(table) if r['name'] in actual}
    print('PASS all selected repeated-name fingerprints agree with independent replay',label,len(actual))
with (out/'independent'/'environment-axioms.tsv').open('w') as f:
    f.write('name\tpresentInFullImport\tinStrictProjectClosure\n')
    for n in ext['declared_axioms']:f.write(f'{n}\ttrue\t{str(n in tight["declared_axioms"]).lower()}\n')
# Lean source ranges may belong to the selected owner of a declaration shared by two modules.
ranges={r['name']:r for r in getrows(out/'lean-axioms.tsv.gz')}
diff=[];found=0
for row in getrows(out/'written-theorems.tsv.gz'):
    r=ranges[row['fullName']]
    assert r['theorem']=='true'
    if r['module']!=row['file'].replace('/','.') or r['selectionLine']!=row['start']:
        diff.append([row['fullName'],row['file'],row['start'],r['module'],r['selectionLine']])
    else:found+=1
with (out/'selection-range-differences.tsv').open('w') as f:
    f.write('name\tsource\tline\tmergedOwner\townerLine\n')
    for xrow in diff:f.write('\t'.join(xrow)+'\n')
assert found+len(diff)==tr['handwritten_occurrences']
print('Exact Lean source-selection line matches',found,'exceptions',len(diff),diff[:2])
res=dict(project_terms=len(proj),project_theorems=len(proof),strict_closure=len(whole),both_strict_table_sha256=x,
        strict_endpoint_terms=chosen,extra_modules=len(checks),additional_theorem_occurrences=sum(int(i) for n,i in checks),
        additional_closure=extras,external_full=ext,external_strict=tight,external_extended=extended,exact_ranges=found,other_ranges=len(diff))
(out/'replay-summary.json').write_text(json.dumps(res,ensure_ascii=False,indent=2)+'\n')
print('PASS all fresh replay gates and all no-placeholder checks completed.')
