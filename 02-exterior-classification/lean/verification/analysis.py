#!/usr/bin/env python3
"""Reachability by actual constant references. Run at the source bundle root."""
from pathlib import Path as P
import collections, json, csv, gzip, sys
from graph import Graph,gztext
if not __debug__: raise RuntimeError('Run without -O')
out=P(sys.argv[1])
g=Graph(out/'kernel-dependencies.tsv.gz')
mods=set(P('verification/modules.txt').read_text().splitlines())
targets=dict(x.split('\t') for x in P('verification/targets.tsv').read_text().splitlines())
assert set(g.imports)==mods==g.module_graph('C30RPublishedAndActualSectionEndAcceptance')
print('Module inventory, combined import closure and module headers agree:',len(mods))
print('Typed graph',len(g.names),'vertices',sum(map(len,g.ty)),'type edges',sum(map(len,g.pf)),'body + constructor edges')
print('Project kinds',dict(collections.Counter(g.kind[i] for i in g.proj)))
gate={'propext','Classical.choice','Quot.sound'}
assert {g.names[i] for i,k in enumerate(g.kind) if k=='axiom'}==gate
assert not [n for n in ('sorryAx','Lean.sorryAx','Lean.ofReduceBool','Lean.ofReduceNat','ofReduceBool','ofReduceNat') if n in g.idx]
summary={};reach={};ty={};body={};imports={};pred={}
def link(i,j):
    return 'root' if j==-1 else ('T' if i in g.ty[j] else '')+('B' if i in g.pf[j] else '')
def path(k,i):
    if i not in pred[k]:return []
    ids=g.route(pred[k],i)
    return ['['+link(j,pred[k][j])+']'+g.names[j] for j in ids]
for tag,n in targets.items():
    i=g.idx[n]
    assert i in g.proj and g.kind[i]=='thm'
    pred[tag]=g.walk(i)
    reach[tag]=s=set(pred[tag])
    ty[tag]=set(g.walk(i,'type'))
    body[tag]=set(g.walk(i,'body'))
    assert ty[tag]|body[tag]==s
    imports[tag]=g.module_graph(g.mod[i])
    assert all(g.mod[j] in imports[tag] for j in s & g.proj)
    axioms=sorted(g.names[j] for j in s if g.kind[j]=='axiom')
    assert set(axioms)<=gate
    assert all(g.flag[j]=='safe' for j in s)
    if tag in ['M','E1','E2','S','P','T']:assert set(axioms)==gate
    summary[tag]=dict(name=n,module=g.mod[i],id=i,imports=len(imports[tag]),terms=len(s),project_terms=len(s&g.proj),
        project_theorems=sum(g.kind[j]=='thm' for j in s&g.proj),type_terms=len(ty[tag]),proof_terms=len(body[tag]),
        term_modules=len({g.mod[j] for j in s&g.proj}),axioms=axioms)
    print(tag,summary[tag],flush=True)
    with gztext(out/(tag+'-predecessors.tsv.gz')) as f:
        f.write('id\tparent\tlink\n')
        for j,p in pred[tag].items():f.write(f'{j}\t{p}\t{link(j,p)}\n')
with (out/'bridge-paths.tsv').open('w') as f:
    f.write('from\tto\tdistance\tshortest path by incoming edge kind\n')
    for src,ds in [('P',['M','K','C','R']),('T',['E2','E1','K','C']),('E2',['E1']),('K',['C']),('R',['K'])]:
        for dst in ds:
            dest=g.idx[targets[dst]]
            p=path(src,dest)
            assert p and dest in body[src] and dest not in ty[src],(src,dst)
            print('proof path',src,'to',dst,len(p)-1)
            f.write(f'{src}\t{dst}\t{len(p)-1}\t'+' '.join(p)+'\n')
    for src in ['P','T']:
        for destname in ['EMClassification.OriginalCutEnds.allDirectionsListed','EMClassification.OriginalCutEnds.represents','EMClassification.OriginalCutEnds.ClosedCut']:
            dest=g.idx[destname]
            assert dest in ty[src],(src,destname)
            p=path(src,dest)
            f.write(f'{src}\t{destname}\t{len(p)-1}\t'+' '.join(p)+'\n')
    for tag in ['M','E1','E2','P','T']: assert g.idx[targets['S']] not in reach[tag]
print('PASS classification and end-estimate entries use the equivalence in the proof, not a new premise')
total=set.union(*reach.values())
print('target union',len(total),'project',len(total&g.proj))
with gztext(out/'project-names.tsv.gz') as f:
    f.write('id\tname\tmodule\tkind\tsafety\tviaType\tviaProof\n')
    for i in sorted(g.proj):
        f.write('\t'.join([str(i),g.names[i],g.mod[i],g.kind[i],g.flag[i],','.join(t for t in targets if i in ty[t]),','.join(t for t in targets if i in body[t])])+'\n')
permod=collections.Counter(g.mod[i] for i in g.proj)
parts={k:collections.Counter(g.mod[i] for i in s&g.proj) for k,s in reach.items()}
with (out/'project-reach.tsv').open('w') as f:
    f.write('module\tdeclarations\timportedBy\t'+'\t'.join(targets)+'\n')
    for m in sorted(mods):
        f.write('\t'.join([m,str(permod[m]),','.join(k for k in targets if m in imports[k]),*[str(parts[k][m]) for k in targets]])+'\n')
# A written landmark may be present without being used by any particular endpoint.
landmarks=list(csv.DictReader(P('verification/landmarks.tsv').read_text().splitlines(),delimiter='\t'))
counts=collections.Counter();unchanged=0
tags=['M','E1','E2','P','T']
with (out/'landmarks-resolved.tsv').open('w') as f, gztext(out/'landmark-paths.tsv.gz') as paths:
    f.write('section\tfile\tline\tname\tid\tviaType\tviaProof\t'+'\t'.join(tags)+'\tcheck\n')
    paths.write('name\tanchor\tdistance\tpathWithIncomingEdgeKind\n')
    for item in landmarks:
        n=item['qualified'];i=g.idx[n]
        assert i in g.proj and g.mod[i].replace('.','/')+'.lean'==item['file'],(n,g.mod[i])
        m=P('proof')/item['file']
        assert item['symbol'].split('.')[-1] in m.read_text().splitlines()[int(item['start'])-1],item['symbol']
        ds=[]
        for k in tags:
            seq=path(k,i)
            ds.append(str(len(seq)-1) if seq else '—')
            if seq:
                counts[k]+=1
                paths.write(f'{n}\t{k}\t{len(seq)-1}\t'+' '.join(seq)+'\n')
            if k in ['M','E1','E2']:
                assert item[k]==ds[-1],(n,k,ds[-1],item[k])
                unchanged+=1
        f.write('\t'.join([item['section'],item['file'],item['start'],n,str(i),
            ','.join(t for t in tags if i in ty[t]),','.join(t for t in tags if i in body[t]),*ds,item['check']])+'\n')
print('PASS all',len(landmarks),'original landmarks located with unchanged distances or absence in all',unchanged,'old comparisons')
print('path totals',dict(counts))
assert len(landmarks)==195 and sum(counts[k] for k in tags[:3])==324
(out/'anchors.json').write_text(json.dumps(dict(roots=summary,roots_union=len(total),project_terms_in_union=len(g.proj&total),landmarks=len(landmarks),paths=counts),indent=2)+'\n')
print('PASS graph integrity and application paths')
