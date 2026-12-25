"""Generate typed examples with a known verdict, without running a checker."""
from pathlib import Path
import json, csv, hashlib, random
root=Path(__file__).resolve().parent
def encode(o):return json.dumps(o,sort_keys=True,separators=(',',':'))
class Export:
    def __init__(self):
        self.rows=[{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":"4b0b4e960f459d46bcc702df65fcda065cba602f","version":"4.38.0-rc1"}}}]
        self.memo={};self.names={};self.ident=self.name('x')
        self.rows.append({'il':1,'succ':0})
        self.rows.append({'il':2,'succ':1})
    def name(self,s):
        if s not in self.names:
            i=len(self.names)+1
            self.names[s]=i
            self.rows.append({'in':i,'str':{'pre':0,'str':s}})
        return self.names[s]
    def e(self,t,v):
        k=encode({t:v})
        if k not in self.memo:
            i=len(self.memo)
            self.rows.append({'ie':i,t:v});self.memo[k]=i
        return self.memo[k]
    def bind(self,t,a,b):return self.e(t,dict(type=a,body=b,name=self.ident,binderInfo='default'))
    def many(self,t,d,b,n):
        for _ in range(n):b=self.bind(t,d,b)
        return b
    def var(self,k):return self.e('bvar',k)
    def app(self,f,a):return self.e('app',dict(fn=f,arg=a))
    def const(self,n):return self.e('const',dict(name=n,us=[]))
    def let(self,domain,value,body):return self.e('letE',dict(name=self.ident,type=domain,value=value,body=body,nondep=False))
    def decl(self,n,ty,val):
        i=self.name(n)
        self.rows.append({'def':dict(name=i,all=[i],type=ty,value=val,hints={'regular':1},levelParams=[],safety='safe')})
        return self.const(i)
    def data(self):return ('\n'.join(map(encode,self.rows))+'\n').encode()
def example(k,level,transparent,slot,reverse):
    # F is either opaque, or the projection at k//2. Different names
    # idA and idB are both the identity. Compare F (idA x_1) ... with
    # F (idB x_1) ... in an application where a passing argument must
    # inhabit the latter. One changed position at a time, in both
    # directions. Transparent projections can ignore a changed position.
    e=Export()
    d=e.e('sort',level)
    tp=e.bind('forallE',d,d)
    ident=e.bind('lam',d,e.var(0))
    left=e.decl('idA',tp,ident)
    right=e.decl('idB',tp,ident)
    if reverse:left,right=right,left
    headtype=e.many('forallE',d,d,k)
    if transparent:
        head=e.decl('F',headtype,e.many('lam',d,e.var(k-1-k//2),k))
    else:
        n=e.name('F')
        e.rows.append({'axiom':dict(levelParams=[],name=n,type=headtype,isUnsafe=False)})
        head=e.const(n)
    def f(name,under,change):
        body=head
        for j in range(k):
            index=k if change and j==slot else j
            body=e.app(body,e.app(name,e.var(index+under)))
        return body
    lhs=f(left,0,False)
    rhs=f(right,1,True)
    # Force explicit application as well as comparison at the binder.
    witness=e.bind('lam',rhs,e.var(0))
    body=e.app(witness,e.var(0))
    value=e.many('lam',d,e.bind('lam',lhs,body),k+1)
    typ=e.many('forallE',d,e.bind('forallE',lhs,rhs),k+1)
    e.decl('checkApp',typ,value)
    return e.data(),int(slot>=0 and (not transparent or slot==k//2))

directory=root/'frontier-inputs'
directory.mkdir(exist_ok=True)
with (root/'frontier-cases.csv').open('w',newline='') as fp:
    writer=csv.writer(fp)
    writer.writerow(['file','sha256','expected','level','arity','slot','projection','reverse'])
    for k in (1,2,3,4,5,6,7,8,12,16):
        for level in range(2):
            for transparent in (False,True):
                for slot in range(-1,k):
                    for reverse in (False,True):
                        body,answer=example(k,level,transparent,slot,reverse)
                        h=hashlib.sha256(body).hexdigest()
                        n=h[:20]+'.ndjson'
                        (directory/n).write_bytes(body)
                        writer.writerow([n,h,answer,level,k,slot,int(transparent),int(reverse)])
