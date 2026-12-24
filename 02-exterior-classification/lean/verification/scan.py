#!/usr/bin/env python3
# Lexical lead generator for the Lean sources. Not used for kernel trust.
from pathlib import Path
import os,json,collections,re,gzip,sys
from graph import gztext
if not __debug__: raise RuntimeError('Run without -O')
out=Path(sys.argv[1])
index={}
byname=collections.defaultdict(list)
trigger=re.compile(r"(?<![\w.'])(?:axioms?|sorry(?:Ax)?|admit|admitted|native_decide|unsafe|partial|extern|implemented_by|opaque|run_tac|run_cmd|elab|syntax|macro|macro_rules|builtin_initialize|initialize|register_builtin_option|register_option|addDecl|addAndCompile|compileDecl|setEnv|modifyEnv|withEnv|getEnv|unsafeCast|implementedBy|trustLevel|traceCompiler|ofReduceBool|ofReduceNat|lcProof|exact\?|simp\?|by_contra\?|by_contradiction\?|decide\+native)(?![\w'])|#(?:eval|reduce|run|exit)|\u202e|[\u2066-\u2069]")
cmd=re.compile(r"^\s*(?:@\[[^\n]*?\]\s*)?(?:(?:noncomputable|private|protected|local|scoped|unsafe|partial)\s+)*(def|instance|theorem|lemma|axiom|opaque|structure|class|inductive|abbrev)\s+([^\s\[\](){},:;⦃⦄]+)")
stop=re.compile(r"^(?:end\b|section\b|noncomputable section|namespace\b|set_option|variable\b|#(?:print|check)|open\b|@\[)")
tok=re.compile(r'/-|-/|--|"(?:\\.|[^"\\])*"')
def lex(s):
    # Tokenize comment delimiters ahead of string literals in comments.
    res=[]; pos=0;dep=0
    while pos<len(s):
        if dep:
            match=comment.search(s,pos)
        else: match=tok.search(s,pos)
        if not match:
            res.append(s[pos:] if not dep else '\n'*s.count('\n',pos));break
        a,b=match.span();tt=match[0]
        res.append(' '+'\n'*s.count('\n',pos,a) if dep else s[pos:a])
        if tt=='/-':dep+=1
        elif tt=='-/' and dep:dep-=1
        elif tt=='--' and not dep:
            b=s.find('\n',b)
            if b<0:break
        elif tt.startswith('"'):res.append(' '+'\n'*tt.count('\n'))
        elif not dep:res.append(tt)
        pos=b
    if dep: raise ValueError('unclosed comment')
    return ''.join(res)
comment=re.compile(r'/-|-/')
alltrig=[];kinds=collections.Counter();tt=collections.Counter()
for f in sorted(Path('proof').rglob('*.lean')):
    fn=f.relative_to('proof').with_suffix('').as_posix()
    source=f.read_text(encoding='utf8')
    lines=source.split('\n')
    clean=lex(source).split('\n')
    assert len(lines)==len(clean),(fn,len(lines),len(clean))
    block=None
    for i,c in enumerate(clean,1):
        if not c.strip(): continue
        for tg in sorted(set(trigger.findall(c))):
            tt[tg]+=1
            alltrig.append((tg,fn,i,lines[i-1].strip().replace('\t',' ')[:600]))
        mat=cmd.match(c)
        if (mat or stop.match(c)) and block:
            block[2]=i-1
            block=None
        if mat:
            kind,name=mat.groups()
            block=[fn,i,len(clean),kind,name]
            byname[name].append(block)
            index.setdefault(fn,[]).append(block)
            kinds[kind]+=1
with gztext(out/'declarations.tsv.gz') as fp:
    fp.write('file\tstart\tend\tkind\tname\n')
    for fn,it in index.items():
        for rec in it:fp.write('\t'.join(map(str,rec))+'\n')
with open(out/'indicators.tsv','w',encoding='utf8') as fp:
    fp.write('indicator\tfile\tline\ttext\n')
    for rec in alltrig:fp.write('\t'.join(map(str,rec))+'\n')
if len(sys.argv)>2:json.dump(byname,open(sys.argv[2],'w'),ensure_ascii=False)
print('lexical inventory',dict(kinds))
print('indicators',dict(tt))
assert not set(tt)-{'admit','admitted','axioms','macro','opaque','run_tac'},tt
assert all('#print axioms ' in row[-1] for row in alltrig if row[0]=='axioms')
assert not [r for r in alltrig if r[0]=='admit' and re.fullmatch(r'(?:.*(?:by|=>|·|;)\s+)?admit\s*',r[-1])]
print('all axioms tokens are #print commands. Inspect lexical leads with the compiled term and kernel passes.')
assert kinds['theorem']+kinds['lemma']>=25045
assert not kinds['axiom']
