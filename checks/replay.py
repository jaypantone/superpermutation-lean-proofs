"""Two-sided tests of the schedule with genuine tag rotations and lazy command sectors.

This checks the finite control rules, not the density calculation. For small tests
we certify a depth when every block there works for all three colors. Each box
starts with an assigned number of such depths and can be changed at one site.
All other depths have at least one empty block. This stronger test has the
required one-edit property. The paper instead counts successful depths separately
on each request path and takes their minimum. We may translate each color sum
independently by a constant throughout these tests.
"""
from collections import Counter
from functools import lru_cache
from hashlib import blake2b
from itertools import product
from random import Random
import sys
from schedule import Tree
from ternary import index

def select(w,c,inv=False):
    # Interchange the copies and negate the colors to use chronological order.
    return index(tuple(-a%3 for a in w), -c%3, not inv)

def complete(w):
    return all(select(w,c) is not None for c in range(3))

ALL = [w for w in product(range(3),repeat=7) if complete(w)]
assert len(ALL)==54
RING=64
N=9
EMPTY=(0,)*36
def add(x,y,sign=1):
    return tuple((a+sign*b)%3 for a,b in zip(x,y))

def entropy(key):
    return int.from_bytes(blake2b(repr(key).encode(),digest_size=8).digest(),'little')

class System(Tree):
    def __init__(self,K,seed):
        super().__init__(K)
        self.seed=seed
        rng=Random(seed)
        self.tag=tuple(rng.choices(range(3),k=self.H*N))
        self.time=rng.randrange(RING)
        self.edits={}
        self.registers={}
        self.lights=Counter()
        self.p0=rng.randrange(3**12)
        self.stat=Counter()
        self.levels={}
        self.fields={}

    def snapshot(self):
        return (self.tag, self.time, self.edits.copy(), self.registers.copy(),
                +self.lights)

    def initial(self,cell):
        if cell not in self.levels:
            a=entropy((self.seed,cell))
            n=(0,0,0,1,2,3,4,5,6,6,7,7,8,8,9,9)[a%16]
            if len(cell[0])==1: n=N
            self.levels[cell]=n,(a>>6)%3
        return self.levels[cell]

    def summary(self,cell):
        if cell not in self.edits:
            return self.initial(cell)
        return self.edits[cell][-1]

    def reg(self,key):
        if key in self.registers: return self.registers[key]
        if key not in self.fields:
            self.fields[key]=tuple(Random(entropy((self.seed,'R',key))).choices(range(3),k=36))
        return self.fields[key]

    def setreg(self,key,z):
        self.registers.pop(key,None)
        if z!=self.reg(key):
            self.registers[key]=z

    def light(self,v):
        return (self.lights[v]+entropy((self.seed,'L',v)))%3

    def update_light(self,v,sign):
        self.lights[v]=(self.lights[v]+sign)%3

    def key(self,e,time):
        return time%RING,self.level(e)

    def cellstep(self,cell,cmd,inverse,probe=False):
        """Return (new mobile, edit, new summary, chosen site), without applying it."""
        h=self.H+1-len(cell[0])
        n0,m0=self.initial(cell)
        n,m=self.summary(cell)
        for l in range((h-1)*N,(h-1)*N+max(n0,1)):
            u,c=self.tag[:l],self.tag[l]
            identifier=(cmd,l,u)
            rng=Random(entropy((self.seed,cell,identifier)))
            if not n0:
                if rng.randrange(5)==0: continue
                word=(rng.randrange(3),)
            else:
                word=rng.choice(ALL)
            if cell in self.edits and self.edits[cell][0]==identifier:
                _,z,(aa,bb),_=self.edits[cell]
                word=word[:z]+((aa[l]-1)%3,)+word[z+1:]
            pos=select(word,c,inverse)
            if pos is None: continue
            def make(color):
                return u+(color%3,)+tuple(rng.choices(range(3),k=len(self.tag)-l-1))
            pair=(make(c+1),make(c+2))
            if cell in self.edits and self.edits[cell][:2]==(identifier,pos):
                pair=self.edits[cell][2]
            a,b=pair
            assert a[l]==(c+1)%3 and b[l]==(c+2)%3 and a[:l]==b[:l]==u
            new,pair=(b,(self.tag,a)) if inverse else (a,(b,self.tag))
            w2=word[:pos]+(new[l],)+word[pos+1:]
            n2=n-int(complete(word))+int(complete(w2))
            m2=(m+(-1 if inverse else 1))%3
            if cell in self.edits:
                assert self.edits[cell][:2]==(identifier,pos)
                assert (n2,m2)==(n0,m0)
                # Regenerate the original pair, including all trailing digits.
                original=Random(entropy((self.seed,cell,identifier)))
                if n0: base=original.choice(ALL)[pos]
                else:
                    original.randrange(5)
                    base=original.randrange(3)
                rng=original
                expected=make(base+1),make(base+2)
                stop=h*N if probe else len(self.tag)
                assert all(x[:stop]==y[:stop] for x,y in zip(pair,expected))
                edit=None
            else:
                edit=identifier,pos,pair,(n2,m2)
            return new,edit,(n2,m2),(l,pos)
        return None

    def apply(self,cell,result,sign):
        self.tag,edit,summary,_=result
        if edit is None: del self.edits[cell]
        else: self.edits[cell]=edit
        assert self.summary(cell)==summary

    def barrier(self,e,g):
        return next(h for h in range(g,self.H+1) if self.summary(self.cell(e,h))[0]>=6)

    def forecast_word(self,e,g,overrides=None):
        """Overrides supply only the two previously changed box summaries."""
        def get(t,h):
            k=self.cell(t,h)
            if overrides and k in overrides: return overrides[k]
            return self.summary(k)
        F=[]
        for weak in (2,3,4):
            w=next(h for h in range(g,self.H+1) if get(e,h)[0]>=weak)
            for delta in (0,1):
                b=next((h for h in range(g,self.H+1)
                        if (delta if h==w else get(e,h)[0]>=6)),self.H)
                query=self.after(e,b)
                if query is None:
                    F.extend([0]*6)
                    continue
                f,start=query
                items=[get(f,h) for h in range(start,self.H+1)]
                for r in (2,3,4):
                    i=next(i for i,(n,m) in enumerate(items) if n>=r)
                    F.extend((sum(m for n,m in items[:i+1])%3,
                              sum(n>=r for n,m in items)%3))
        assert len(F)==len(EMPTY)
        return tuple(F)

    def command(self,e,time,z,z2,f2,z3):
        return (e.role,time%RING,self.p0,
                tuple(self.light(v) for v in sorted(self.read_lamps(e))),z,z2,f2,z3)

    def forward(self):
        e,g=self.root
        trace=[]
        Z=[]
        F=[]
        while True:
            prev=self.key(e,self.time)
            f=self.forecast_word(e,g)
            z=add(self.reg(prev),f)
            cmd=self.command(e,self.time,z,Z[-2] if len(Z)>=2 else (),
                             F[-2] if len(F)>=2 else (), Z[-3] if len(Z)>=3 else ())
            for k in range(g,self.H+1):
                cell=self.cell(e,k)
                result=self.cellstep(cell,cmd,False)
                if result is not None: break
            assert result is not None
            Z.append(z)
            F.append(f)
            self.setreg(prev,z)
            self.time=(self.time+1)%RING
            self.update_light(self.lamp(e,k),1)
            self.apply(cell,result,1)
            b=self.barrier(e,g)
            assert g<=k<=b
            trace.append((e,g,b,k,cmd))
            self.stat['jobs']+=1
            self.stat['higher than home']+=k>self.level(e)
            self.stat['succeeded before barrier']+=k<b
            self.stat['first matching attempt failed']+=k>g
            self.stat['ready became unready']+=self.initial(cell)[0]==6 and result[2][0]==5
            nxt=self.after(e,b)
            if nxt is None: return trace
            e,g=nxt

    def scan(self):
        e,g=self.root
        prefix=[]
        while True:
            b=self.barrier(e,g)
            prefix.append((e,g,b))
            nxt=self.after(e,b)
            if nxt is None: return prefix
            e,g=nxt

    def decode_request(self,seq):
        """Decode the last request using only normalized fields and the current raw tape."""
        end=len(seq)-1
        first=next((i+1 for i in reversed(range(end)) if self.reset(seq[i][0],seq[i][2])),0)
        def t(i):return (self.time+i-len(seq))%RING
        def z(i):
            return self.reg(self.key(seq[i][0],t(i))) if i>=0 else ()
        overrides={}
        def request(i):
            f=() if i<2 else self.forecast_word(seq[i-2][0],seq[i-2][1],overrides)
            return self.command(seq[i][0],t(i),z(i),z(i-2),f,z(i-3))
        for i in range(max(0,first-2),end):
            e,g,b=seq[i]
            cmd=None
            for h in range(g,b):
                if cmd is None: cmd=request(i)
                cell=self.cell(e,h)
                step=self.cellstep(cell,cmd,True,probe=True)
                if step is not None:
                    overrides[cell]=step[2]
                    break
            else:
                cell=self.cell(e,b)
                n,m=self.summary(cell)
                assert n>=6
                overrides[cell]=n,(m-1)%3
        return request(end)

    def reverse(self):
        # No forward trace is supplied here.
        seq=self.scan()
        undone=[]
        while seq:
            e,g,b=seq[-1]
            cmd=self.decode_request(seq)
            for k in range(g,b+1):
                cell=self.cell(e,k)
                result=self.cellstep(cell,cmd,True)
                if result is not None: break
            assert result is not None
            self.apply(cell,result,-1)
            self.update_light(self.lamp(e,k),-1)
            self.time=(self.time-1)%RING
            key=self.key(e,self.time)
            self.setreg(key,add(self.reg(key),self.forecast_word(e,g),-1))
            seq.pop()
            undone.append((e,g,b,k,cmd))
        return undone[::-1]

def check(seed,reverse_first):
    H=2+seed%6
    rng=Random(100*seed+7)
    K=(0,)+tuple(rng.randrange(1,4) for j in range(H))
    z=System(K,seed)
    state=z.snapshot()
    if reverse_first:
        a=z.reverse()
        b=z.forward()
    else:
        a=z.forward()
        b=z.reverse()
    assert len(a)==len(b)
    for x,y in zip(a,b):
        assert x==y,(seed,x[:4],y[:4])
    assert z.snapshot()==state,seed
    return z.stat

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 180
    for direction in (False,True):
        totals=Counter()
        for seed in range(n):
            totals.update(check(seed,direction))
        print(n,'reverse-first' if direction else 'forward-first','sweeps',dict(totals),flush=True)
