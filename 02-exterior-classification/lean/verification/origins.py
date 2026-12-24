#!/usr/bin/env python3
"""Match every resolved module of the production target to the pinned inputs or fresh receipts.
Run at the project root, after the inventory, environment, terms and basis stages.
"""
from pathlib import Path
import csv, gzip, hashlib, os, sys, re, subprocess, json, collections
from graph import gztext
if not __debug__:raise RuntimeError('Run without -O')
rec=Path(sys.argv[1])
def rows(name):
    src=rec/name
    with (gzip.open(src,'rt',encoding='utf-8') if name.endswith('.gz') else src.open(encoding='utf-8')) as f:
        yield from csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE)
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
system=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve(strict=True)
deps=Path('.lake/packages').resolve(strict=True)
pins=json.loads(Path('lake-manifest.json').read_text())['packages']
base={p['name']:(deps/p['name']/'.lake/build').resolve() for p in pins}
base['toolchain']=system
base['project']=Path('.lake/build').resolve(strict=True)
assert len(base)==11 and len(set(base.values()))==11
expected={}
for r in rows('toolchain-and-external.tsv.gz'):
    g,rel=r['group'],r['path']
    if not rel.startswith('lib/lean/') or not rel.endswith('.olean'):continue
    key=rel[len('lib/lean/'):-len('.olean')].replace('/','.')
    expected.setdefault(key,[]).append((g,base[g]/rel,int(r['bytes']),r['SHA256']))
project=set(Path('verification/modules.txt').read_text().splitlines())
for r in rows('objects.tsv'):
    mod=r['module']
    assert mod in project
    expected.setdefault(mod,[]).append(('project',base['project']/'lib/lean'/(mod.replace('.','/')+'.olean'),int(r['bytes']),r['sha256']))
read=tuple(rows('resolved-modules.tsv.gz'))
mods=[r['module'] for r in read]
assert len(mods)==len(set(mods)) and project<=set(mods)
assert mods==[x['module'] for x in rows('environment-imports.tsv.gz')]
assert mods[-1]=='C30RPublishedAndActualSectionEndAcceptance'
basis=(rec/'basis.log').read_text()
assert f'PASS isolated standard axioms and quotient primitives, {len(mods)} resolved modules' in basis
assert f'Init-only search path [{system}/lib/lean]' in basis
for n in ['propext','Classical.choice','Quot.sound','Quot','Quot.mk','Quot.ind','Quot.lift']:
    owner='Init.Core' if n=='propext' else 'Init.Prelude'
    assert f'PASS {n} owner={owner} occurrences=1 levels=' in basis
print('PASS same levels, types, kinds and origins as isolated Init, one raw copy each',flush=True)
count=collections.Counter()
with gztext(rec/'resolved-objects.tsv.gz') as out:
    out.write('module\tgroup\tSHA256\tbytes\trelativePath\n')
    for row in read:
        mod=row['module']
        assert len(expected.get(mod,()))==1,(mod,expected.get(mod))
        g,p,size,digest=expected[mod][0]
        live=Path(row['object'])
        assert live.resolve(strict=True)==p and not live.is_symlink() and live.is_file(),(mod,live,p)
        assert (g=='project')==(mod in project)
        assert p.stat().st_size==size and sha(p)==digest,(mod,p)
        count[g]+=1
        out.write(f'{mod}\t{g}\t{digest}\t{size}\t{p.relative_to(base[g])}\n')
assert count['project']==len(project)==12264 and count['toolchain']>0
assert {'Init.Core','Init.Prelude','Mathlib.Geometry.Manifold.Instances.Real'}<=set(mods)
print('Resolved production modules by origin',dict(sorted(count.items())))
print('PASS exact path and live SHA-256 for all',len(mods),'imported modules. No shadowed objects or unrecorded imports.')

