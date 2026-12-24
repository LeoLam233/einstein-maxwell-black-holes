#!/usr/bin/env python3
"""Resolve the non-print source leads with exact local context. Also check compiled terms."""
from pathlib import Path
from collections import Counter
import csv,hashlib,sys,re
if not __debug__:raise RuntimeError('Run without -O')
out=Path(sys.argv[1])
rows=list(csv.DictReader((out/'indicators.tsv').open(),delimiter='\t',quoting=csv.QUOTE_NONE))
counts=Counter(r['indicator'] for r in rows)
assert counts==dict(admit=62,admitted=3,run_tac=24,macro=11,opaque=1,axioms=19752),counts
analysis=Counter()
files=set()
with (out/'indicator-review.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['indicator','file','line','category','text','sourceSHA256'])
    for r in rows:
        k=r['indicator']
        if k=='axioms':continue
        p=Path('proof')/(r['file']+'.lean')
        raw=p.read_bytes();lines=raw.decode().splitlines()
        pos=int(r['line'])-1
        files.add(p)
        t=lines[pos].strip()
        assert t==r['text'].strip(),(k,p,pos)
        if k in ('admit','admitted'):
            assert not re.search(r'((^|;|=>|<;>|·|\bby)\s*admit\b)|(?:\bexact|:=)\s*admit\s*$',t),t
            if k=='admitted':tag='local variable admitted'
            elif re.search(r'\badmit\s*:',t) or re.search(r'obtain [^:]*⟨[^:]*\badmit\b[^:]*⟩',t):tag='local binding admit'
            else:
                assert any(re.search(r'\badmit\s*:|obtain [^:]*⟨[^:]*\badmit\b[^:]*⟩',s) for s in lines[:pos]),(p,pos,t)
                tag='use of the local variable admit'
        elif k=='run_tac':
            if t.startswith('run_tac Lean.logInfo'):
                assert re.fullmatch('run_tac Lean.logInfo "HJ checkpoint [0-9]+"',t),t
                tag='diagnostic trace'
            else:
                assert t=='run_tac do' and lines[pos+1].strip().startswith('dbg_trace ')
                if lines[pos+2].strip()=='pure ()':tag='debug message'
                else:
                    assert [l.strip() for l in lines[pos+2:pos+9]]==[
                        'let g ← (← Lean.Elab.Tactic.getMainGoal).getDecl',
                        'let free := (Lean.collectFVars {} g.type).fvarIds',
                        'let locals := g.lctx.getFVarIds',
                        'for id in free do','if !locals.contains id then',
                        'dbg_trace ("missing proof target local " ++ toString id.name)','pure ()']
                    tag='free variable and local context diagnostic'
        elif k=='macro':
            if 'spin_components' in t:
                assert '(tactic| simp' in lines[pos+1] and lines[pos+3].endswith('<;> ring)')
                tag='expansion to simp and ring'
            else:
                assert t.endswith('last:ident : term => do')
                assert lines[pos+1].strip().startswith('let mod := Name.num ')
                assert lines[pos+2].strip().startswith('let ns := ')
                assert lines[pos+3].strip()=='pure (mkCIdent (mod ++ ns ++ last.getId))'
                tag='construction of a qualified private name'
        else:
            assert k=='opaque' and t=='opaque actualFillingNativeSelectTrueADMReceipt'
            assert lines[pos+9].endswith(':= by')
            assert 'actualFilling_native_ADM_registers_same_height_in_true_neighborhood' in lines[pos+10]
            assert 'Classical.choose' in lines[pos+11]
            tag='opaque definition by choice from a proved existence theorem'
        analysis[tag]+=1
        w.writerow([k,p,pos+1,tag,t,hashlib.sha256(raw).hexdigest()])
print('Source leads excluding axiom print commands',sum(analysis.values()),'files',len(files))
for label,num in sorted(analysis.items()):print(num,label)
print('PASS all non-print lexical leads classified. Check trusted constants and placeholder scans on actual terms separately.')
