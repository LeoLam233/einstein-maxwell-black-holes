#!/usr/bin/env python3
"""Fingerprint the exact toolchain and pinned package objects. Read-only for external inputs."""
from pathlib import Path
import subprocess,hashlib,gzip,sys,json,argparse,datetime,os
if not __debug__:raise RuntimeError('Run without -O')
def sha(f):
    with f.open('rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def cmd(*argv):return subprocess.check_output(argv,text=True).strip()
ap=argparse.ArgumentParser()
ap.add_argument('archive',type=Path)
ap.add_argument('--record',action='store_true')
args=ap.parse_args()
print(datetime.datetime.now(datetime.timezone.utc).isoformat(),flush=True)
system=Path(cmd('lean','--print-prefix')).resolve(strict=True)
lean=cmd('lean','--version')
assert Path('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.1'
assert '5045d0056413266e57c625dcd7c365b10e377c52' in lean
print(lean,cmd('lake','--version'),sep='\n')
data=['group\tpath\tbytes\tSHA256\n']
def add(group,base,selection):
    files=sorted(f for f in base.rglob('*') if f.is_file() and selection(f))
    total=0
    for f in files:
        tag=str(f.relative_to(base))
        assert '\t' not in tag and '\n' not in tag
        count=f.stat().st_size;total+=count
        data.append(f'{group}\t{tag}\t{count}\t{sha(f)}\n')
    print(group,len(files),'files',total,'bytes',flush=True)
add('toolchain',system,lambda f:True)
external=Path('.lake/packages').resolve(strict=True)
pins=json.loads(Path('lake-manifest.json').read_text())['packages']
assert len(pins)==9
for p in sorted(pins,key=lambda p:p['name']):
    name=p['name']
    dep=external/name
    assert cmd('git','-C',str(dep),'rev-parse','HEAD')==p['rev']
    cmd('git','-C',str(dep),'diff','--quiet','HEAD','--')
    assert not cmd('git','-C',str(dep),'ls-files','--others','--exclude-standard')
    add(name,dep/'.lake/build',lambda f:f.name.endswith(('.olean','.olean.server','.olean.private','.ir','.so','.a','.dll','.dylib')))
print('TOTAL',len(data)-1,'files')
content=''.join(data).encode()
print('Uncompressed inventory SHA-256',hashlib.sha256(content).hexdigest())
if args.record:
    assert not args.archive.exists()
    with gzip.GzipFile(filename='',mode='wb',fileobj=args.archive.open('xb'),mtime=0,compresslevel=5) as f:f.write(content)
with gzip.open(args.archive,'rb') as h:
    assert h.read()==content
print('PASS byte comparison for toolchain files and external package objects')
print(datetime.datetime.now(datetime.timezone.utc).isoformat())
