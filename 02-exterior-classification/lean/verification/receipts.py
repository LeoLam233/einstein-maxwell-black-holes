#!/usr/bin/env python3
"""Check that every registered source was freshly built exactly once in the pinned environment."""
from pathlib import Path as P
import hashlib, collections, sys, json, subprocess, re
if not __debug__: raise RuntimeError('Do not use -O')
out=P(sys.argv[1])
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
src=set(P('verification/modules.txt').read_text().splitlines())
digs={p:h for h,p in (line.split('  ',1) for line in P('verification/PROOF-SHA256SUMS').read_text().splitlines())}
run=(out/'run.log').read_text()
b=(out/'build.log').read_text()
assert 'Zero initial project objects' in run and 'build exit 0' in run
assert '5045d0056413266e57c625dcd7c365b10e377c52' in run and 'Lake version 5.0.0' in run
assert 'Exit status: 0' in b and 'Build completed successfully' in b
assert not re.search('(?m)^error:|sorryAx|declaration uses .sorry.|^.*kernel exception',b,re.I)
completed=collections.Counter(re.findall(r'(?m)^[^\n]*?\[\d+/\d+\]\s+Built (\S+)',b))
assert set(completed)>=src and all(completed[n]==1 for n in src)
assert not any(n in src for n in re.findall(r'(?m)^[^\n]*?\[\d+/\d+\]\s+Replayed (\S+)',b))
print('All',len(src),'project modules have exactly one fresh build receipt. Additional external builds:',len(set(completed)-src))
lines=(out/'paths.txt').read_text().splitlines()
assert len(lines)==5 and lines[0]==str(P.cwd()) and lines[4]==''
assert P(lines[3]).resolve()==P('.lake/c30r-verification-cache').resolve()
pkgs=json.loads(P('lake-manifest.json').read_text())['packages']
sysroot=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
allowed={P('.lake/packages',r['name'],'.lake/build/lib/lean').resolve() for r in pkgs}
base=P('.lake/build/lib/lean')
allowed.update((base.resolve(),(sysroot/'lib/lean').resolve()))
# LEAN_PATH was cleared rather than inherited. Lake can append the empty
# string after the final separator. Treat this as a candidate working directory
# and prove that it contributed no modules. origins.py also checks every path.
items=lines[1].split(':')
if items[-1]=='':
    items.pop()
    assert not any(P.cwd().glob('*.olean'))
    for d in P.cwd().iterdir():
        if d.is_dir() and d.name!='.lake':assert not list(d.rglob('*.olean')),d
    print('One empty trailing path component. No root or source-tree .olean files. See origins.log for all resolved imports.')
assert all(items) and len(items)==len(allowed)
observed={P(p).resolve() for p in items}
assert observed==allowed,(allowed-observed,observed-allowed)
assert not any('.lake/build/lib/lean' in s and P(s).resolve() not in allowed for s in lines[1].split(':'))
print('Nonempty search paths = nine pinned external packages, new project and pinned Lean system library')
def cat(s):
    for pat,k in [(r'sorry|unsound|declaration uses|axiom|untrusted|unsafe|out of memory|timed? ?out|placeholder','review'),
            ('has been deprecated','deprecation'),('Hint:|Try this|try .*simp','suggestion'),
            ('unused|never executed|does nothing|did not consume|not explicitly referenced','unused'),
            ('<;>|resembles constructor','tactics'),('class type|instance parameters','instances'),
            ('is a proposition','definition kind')]:
        if re.search(pat,s,re.I):return k
    return 'other'
wc=collections.Counter()
with (out/'warnings.tsv').open('w') as f:
    f.write('class\tlogLine\tmessage\n')
    for i,s in enumerate(b.splitlines(),1):
        if not s.startswith('warning:'):continue
        msg=re.sub(r'^warning: [^:]+:\d+:\d+: ','',s)
        k=cat(msg); wc[k]+=1;f.write(f'{k}\t{i}\t{s}\n')
assert wc['review']==0,wc
print('warnings retained',sum(wc.values()),dict(wc))
objects={'.'.join(f.relative_to(base).with_suffix('').parts):f for f in base.rglob('*.olean')}
assert set(objects)==src
total=0
with (out/'objects.tsv').open('w') as f:
    f.write('module\tbytes\tsha256\tsourceSHA256\tbuildCount\n')
    for k,obj in sorted(objects.items()):
        source=P('proof')/P(*k.split('.')).with_suffix('.lean')
        assert not obj.is_symlink() and not source.is_symlink()
        size=obj.stat().st_size;total+=size
        h=sha(source); assert h==digs[str(source)]
        f.write(f'{k}\t{size}\t{sha(obj)}\t{h}\t{completed[k]}\n')
print('object bytes',total,'module hashes',len(objects),'receipt sha256',sha(out/'objects.tsv'))
assert not list(base.rglob('*.olean.private')) and not list(base.rglob('*.olean.server'))
if '--require-kernel' in sys.argv:
    kernel=(out/'kernel.log').read_text()
    assert 'checker exit 0' in run and 'replaying C30RPublishedAndActualSectionEndAcceptance with --fresh' in kernel
    assert 'Exit status: 0' in kernel and 'error:' not in kernel
    print('PASS stock leanchecker --fresh')
print('PASS object, input, path and build reconciliation')
