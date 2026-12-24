#!/usr/bin/env python3
"""Exact proof inputs, including all registered Lake globs. Use Python >=3.11."""
from pathlib import Path
from prepare import module_paths, check_links
import argparse, hashlib, tomllib, json, subprocess
p=argparse.ArgumentParser()
p.add_argument('--init',action='store_true')
p.add_argument('--externals',action='store_true')
p.add_argument('--objects',action='store_true')
args=p.parse_args()
if not __debug__: raise RuntimeError('Use Python without -O')
def sha(f):
    with f.open('rb') as src: return hashlib.file_digest(src,'sha256').hexdigest()
check_links(module_paths())
root=Path('proof')
paths=sorted(root.rglob('*.lean'))
mods={'.'.join(f.relative_to(root).with_suffix('').parts):f for f in paths}
assert len(mods)==len(paths)==12264
assert not [p for p in root.rglob('*') if p.is_symlink() or (p.is_file() and p.suffix!='.lean')]
text=''.join(f'{sha(f)}  {f}\n' for f in [Path('lean-toolchain'),Path('lake-manifest.json'),Path('lakefile.toml'),*paths])
listing=''.join(m+'\n' for m in sorted(mods))
for path,content in [('verification/PROOF-SHA256SUMS',text),('verification/modules.txt',listing)]:
    f=Path(path)
    if args.init:
        assert not f.exists()
        f.write_text(content)
    else:
        assert f.read_bytes()==content.encode(),path
lib=tomllib.loads(Path('lakefile.toml').read_text())['lean_lib'][0]
covered=set()
for g in lib['globs']:
    if g.endswith('.+'): covered.update(m for m in mods if m.startswith(g[:-1]))
    else:
        assert g in mods,g
        covered.add(g)
assert covered==set(mods)
print('registered Lean modules',len(mods),'proof+config list SHA256',sha(Path('verification/PROOF-SHA256SUMS')))
if args.externals:
    packages=json.loads(Path('lake-manifest.json').read_text())['packages']
    assert {x['name'] for x in packages}=={q.name for q in Path('.lake/packages').iterdir() if q.is_dir()}
    for item in packages:
        base=Path('.lake/packages')/item['name']
        def git(*a):return subprocess.check_output(['git','-C',str(base),*a],text=True).strip()
        head=git('rev-parse','HEAD')
        assert head==item['rev']
        git('diff','--quiet','HEAD','--')
        assert not git('ls-files','--others','--exclude-standard')
        ext=base/'.lake/build/lib/lean'
        shadow=['.'.join(f.relative_to(ext).with_suffix('').parts) for f in ext.rglob('*.olean')]
        assert not (set(shadow)&mods.keys()),base
        print(item['name'],head,git('remote','get-url','origin'),len(shadow),'external .olean files')
if args.objects:
    obj=Path('.lake/build/lib/lean')
    objects={'.'.join(f.relative_to(obj).with_suffix('').parts):f for f in obj.rglob('*.olean')}
    assert objects.keys()==mods.keys(),(len(objects),len(mods))
    print('project .olean files',len(objects),'verified identical module set')
print('PASS')
