"""Read the fresh Lean kernel dump from Dependencies.lean. Run at the project root."""
from pathlib import Path
from collections import Counter,defaultdict,deque
from itertools import chain
from functools import partial
import sys, json, re, gzip, hashlib
from array import array
from contextlib import contextmanager
@contextmanager
def gztext(p):
    import io
    with open(p,'wb') as a, gzip.GzipFile(filename='',mode='wb',fileobj=a,compresslevel=5,mtime=0) as z, io.TextIOWrapper(z,encoding='utf8') as t:yield t

class Graph:
    def __init__(self,path):
        self.imports={}
        self.names=[];self.kind=[];self.mod=[];self.flag=[];self.ty=[];self.pf=[]
        self.missing=[]
        opener=gzip.open if str(path).endswith('.gz') else open
        with opener(path,'rt',encoding='utf8') as fh:
            for line in fh:
                t=line.rstrip('\n').split('\t')
                if t[0]=='M':
                    assert t[1] not in self.imports
                    self.imports[t[1]]=t[2].split()
                    continue
                if t[0]=='X':
                    self.missing.append(t)
                    t=['D',t[1],t[2],'?','unknown','unknown','','']
                assert t[0]=='D' and int(t[1])==len(self.names),(t[0:3],len(self.names))
                self.names.append(t[2]);self.mod.append(sys.intern(t[3]))
                self.kind.append(sys.intern(t[4]));self.flag.append(sys.intern(t[5]))
                self.ty.append(array('I',map(int,t[6].split())))
                self.pf.append(array('I',map(int,t[7].split())))
        self.idx={n:i for i,n in enumerate(self.names)}
        assert not self.missing and len(self.idx)==len(self.names),('missing or nonunique',self.missing[:5],len(self.names)-len(self.idx))
        self.proj={i for i,m in enumerate(self.mod) if m in self.imports}
    def edge(self,i): return chain(self.ty[i],self.pf[i])
    def walk(self,root,mode='all'):
        """Full reachability. 'body' starts at the proof alone. 'type' reads its type alone."""
        seen={root:-1}
        todo=deque([root])
        while todo:
            i=todo.popleft()
            nxt=self.ty[i] if i==root and mode=='type' else self.pf[i] if i==root and mode=='body' else self.edge(i)
            for v in nxt:
                if v not in seen:
                    seen[v]=i;todo.append(v)
        return seen
    def route(self,seen,i):
        rev=[i]
        while (i:=seen[i])!=-1:rev.append(i)
        return rev[::-1]
    def module_graph(self,root):
        s={root};todo=[root]
        while todo:
            i=todo.pop()
            for j in self.imports[i]:
                if j in self.imports and j not in s:s.add(j);todo.append(j)
        return s
