#!/usr/bin/env python3
"""Populate missing external Git checkouts only, without updating any Lake lock."""
from pathlib import Path
import hashlib,json,re,subprocess
if not __debug__:raise RuntimeError('Run without -O')
lock=Path('lake-manifest.json').read_bytes()
assert hashlib.sha256(lock).hexdigest()=='e3960a9c47752ea70e41dbc52daf829e3ea6b435928cec839106acb62e0d9d5a'
base=Path('.lake/packages')
base.mkdir(parents=True,exist_ok=True)
for pkg in json.loads(lock)['packages']:
    url,rev,code=[pkg[k] for k in ('url','rev','name')]
    assert re.fullmatch(r'https://github\.com/[\w.-]+/[\w.-]+',url)
    assert re.fullmatch('[0-9a-f]{40}',rev) and re.fullmatch('[A-Za-z0-9_]+',code)
    path=base/code
    def git(*args):return subprocess.check_output(['git','-C',str(path),*args],text=True).strip()
    if not path.exists():
        print('Fetching missing locked checkout',code,rev,flush=True)
        path.mkdir()
        git('init','--quiet')
        git('remote','add','origin',url)
        git('-c','http.version=HTTP/1.1','fetch','--depth','1','--no-tags','origin',rev)
        git('checkout','--quiet','--detach','FETCH_HEAD')
    assert git('rev-parse','HEAD')==rev,(code,rev)
    git('diff','--quiet','HEAD','--')
    assert not git('ls-files','--others','--exclude-standard')
    print('PASS',code,rev)
assert Path('lake-manifest.json').read_bytes()==lock
