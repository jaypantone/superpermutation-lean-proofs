"""Exhaustive and seeded audits of the barrier schedule. No numerical grade assumptions."""
from dataclasses import dataclass
from functools import lru_cache
from random import Random
from collections import Counter

@dataclass(frozen=True)
class Job:
    # v is the list of child numbers down to AND INCLUDING this edge.
    v: tuple
    op: str
    r: int = -1

    @property
    def role(self):
        return self.op, self.v[-1], self.r

class Tree:
    """K is the list of arities, leaves first (an initial zero)."""
    def __init__(self,K):
        self.K = tuple(K)
        self.H = len(self.K)-1
        self.root = (Job((0,), 'D'), self.H)

    def level(self,e):
        return self.H+1-len(e.v)

    def after(self,e,b):
        d = self.level(e)
        assert d<=b<=self.H
        v, a = e.v, e.v[-1]
        if e.op=='D':
            return Job(v,'C'), b
        if e.op=='C':
            if b==d and d>1:
                return Job(v+(0,), 'D'), d-1
            return Job(v,'U',0), b
        if e.op=='U':
            return Job(v,'S'), b
        assert e.op=='S'
        if b==d and a+1<self.K[d]:
            return Job(v[:-1]+(a+1,), 'D'), d
        if d<self.H:
            return Job(v[:-1], 'U',a+1), max(b,d+1)
        assert b==d and a+1==self.K[d]

    def cell(self,e,h):
        d=self.level(e)
        assert d<=h<=self.H
        # Omits lower ancestry, as the physical box must.
        return e.v[:self.H+1-h],d,e.role

    def bank(self,e,h):
        """Comparable physical key, with primary D,C before child and U,S after it."""
        v,d,(role,a,r)=self.cell(e,h)
        seq=tuple((i,1) for i in v[:-1])
        p=0 if d==h and role in 'DC' else 2
        return seq+((v[-1],p),(d,'DCUS'.index(role),a,r))

    @lru_cache(None)
    def cells(self,e):
        return frozenset(self.cell(e,h) for h in range(self.level(e),self.H+1))

    @lru_cache(None)
    def forecast(self,e,g):
        return frozenset(self.after(e,b)[0] for b in range(g,self.H+1) if self.after(e,b))

    def lamp(self,e,h):
        v,d,_=self.cell(e,h)
        return v[:-1] if d==h else v

    def read_lamps(self,e):
        ls={e.v}
        if e.op=='S':
            if e.v[-1]+1<self.K[self.level(e)]:
                ls.add(e.v[:-1]+(e.v[-1]+1,))
        if e.op=='U' and e.r<self.K[self.level(e)-1]:
            ls.add(e.v+(e.r,))
        if e.op=='C' and self.level(e)>1:
            ls.add(e.v+(0,))
        return ls

    def walk(self,rng,q):
        data=[]
        e,g=self.root
        while True:
            b=g
            while b<self.H and rng.random()<q:
                b+=1
            data.append((e,g,b))
            nxt=self.after(e,b)
            if nxt is None:
                return data
            e,g=nxt

    def reset(self,e,b):
        return e.op=='C' and b==self.level(e)

    def audit_edge(self,stack,i0):
        p=len(stack)-1
        e,g,b=stack[p]
        d=self.level(e)
        assert d<=g<=b<=self.H
        if p:
            a,lo,hi=stack[p-1]
            assert self.after(a,hi)==(e,g)
            assert self.bank(a,hi)<self.bank(e,g)
        # A position from this entire candidate list must be fresh.
        seen=self.cells(e)
        first=max(0,i0-3)
        assert len({(k%64,self.level(stack[k][0])) for k in range(first,p+1)})==p+1-first
        for k in range(max(0,i0-2),p):
            a,lo,hi=stack[k]
            assert self.cells(a).isdisjoint(seen), (a,e,stack)
            if k<p-1:
                for f in self.forecast(a,lo):
                    assert self.cells(f).isdisjoint(seen), (a,f,e,stack)
            if k>=i0:
                assert self.level(a)<=d and hi<=g
                for h in range(d,self.H+1):
                    assert self.lamp(e,h) not in self.read_lamps(a)
        # If a q before this edge ended late at z, a potential first
        # candidate of e below g must be rejected by a signal.
        return p-i0+1

    def audit(self,data):
        used=set()
        i0=0
        runs=0
        for i,(e,g,b) in enumerate(data):
            assert self.cells(e).isdisjoint(used), (e,data)
            used.update(self.cell(e,h) for h in range(g,b+1))
            runs=max(runs,self.audit_edge(data[:i+1],i0))
            if self.reset(e,b):
                i0=i+1
        assert self.after(e,b) is None
        return runs

    def exhaustive(self,maxprefix=500000):
        """Traverse the trie of all finish choices, checking common prefixes just once."""
        stack=[]
        used=set()
        counts=Counter()
        def go(e,g,i0):
            assert self.cells(e).isdisjoint(used), (e,stack)
            for b in range(g,self.H+1):
                stack.append((e,g,b))
                used.add(self.cell(e,b))
                l=self.audit_edge(stack,i0)
                counts['span']=max(counts['span'],l)
                counts['cuts']+=1
                assert counts['cuts']<=maxprefix
                nxt=self.after(e,b)
                if nxt:
                    go(*nxt,len(stack) if self.reset(e,b) else i0)
                else:
                    counts['sweeps']+=1
                stack.pop()
            for h in range(g,self.H+1):
                used.remove(self.cell(e,h))
        go(*self.root,0)
        return dict(counts)

if __name__=='__main__':
    rng=Random(123451)
    for K in ((0,3,2),(0,2,1,1),(0,1,2,1),(0,1,1,1,1)):
        print("all",K,Tree(K).exhaustive(),flush=True)
    for K,n in [((0,3,3,3,2),500), ((0,2,2,2,2,2,2,2),200),
                ((0,)+(2,)*18,200), ((0,)+(1,)*64,40)]:
        t=Tree(K)
        count=span=0
        for i in range(n):
            prob=rng.uniform(.02,.9) if t.H<10 else rng.uniform(.3,.95)
            data=t.walk(rng,prob)
            count+=len(data)
            span=max(span,t.audit(data))
        print("seeded",t.H,n,"sweeps",count,"cuts, max span",span,flush=True)

    # Long chains with no restart. At each new level keep the first
    # child interrupted and, if allowed, interrupt the next descent.
    for H in (4, 17, 31, 70):
        t=Tree((0,)+(2,)*H)
        e,g=t.root
        data=[]
        while True:
            d=t.level(e)
            b=g
            if e.op=='D' and (d==1 or e.v[-1]==1) and d<H:
                b=d+1
            data.append((e,g,b))
            nxt=t.after(e,b)
            if not nxt:
                break
            e,g=nxt
        print("long ascents", H,len(data),"cuts, max span", t.audit(data),flush=True)
