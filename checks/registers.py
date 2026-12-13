"""Affine-register tests for the barrier construction using sparse trit vectors.

One implementation generates an admissible increment with only the local
information allowed to a section. A separate implementation encodes a full
state from each virtual snapshot, including delayed writes and receipts.
The two vectors are compared after each step. An extra test moves a section
to a foreign ancestor edge and verifies rejection by the path equation.

Uses small counter lengths for exhaustive carry tests and one full 2,048-
chunk carry. Artificial arities and 12-trit addresses permit overlap of
temporary record storage with lower address fields in the long test.
"""
from dataclasses import dataclass
from random import Random
from collections import Counter
from schedule import Tree
from replay import entropy, add

WIDTH = 12
SPARE = 460


def change(vec,key,d):
    d = (vec.get(key,0)+d) % 3
    if d:
        vec[key]=d
    else:
        vec.pop(key,None)


def write(vec,field,word,sign=1):
    for i,d in enumerate(word):
        if d:
            change(vec,(field,i),sign*d)


def digits(n,size=WIDTH):
    assert 0 <= n < 3**size
    return tuple((n//3**k)%3 for k in range(size))


def offset(h):
    assert h >= 1
    return SPARE+WIDTH*(h-1)


def address(vec,h,a,sign=1):
    if h:
        for j,d in enumerate(digits(a)):
            if d:
                change(vec,offset(h)+j,sign*d)
    else:
        assert a==0


def scratch(vec,stream,word,level,sign=1):
    assert 0 <= stream < 10
    limit=offset(max(1,level-1))
    for j,d in enumerate(word):
        pos = 10*j+stream
        assert pos < limit,(level,pos)
        if d:
            change(vec,pos,sign*d)


def entry(j,z):
    return (1,)*j+(2,)+z


@dataclass(frozen=True)
class Phase:
    kind: str
    path: tuple
    a: int=0
    r: int=-1
    chunk: int=-1


def boundaries(t,events,nchunks):
    """Cut list for a particular schedule; the first and last cuts coincide."""
    q=[Phase("B",())]
    for e,*_ in events:
        a,v=e.v[-1],e.v[:-1]
        if e.op=="D":
            assert q[-1]==Phase("B",v,a)
            q.append(Phase("V",v,a))
        if e.op=="C":
            assert q[-1]==Phase("V",v,a)
            q.append(Phase("B",e.v))
        if e.op=="U":
            assert q[-1]==Phase("B",e.v,e.r)
            q.append(Phase("W",v,a,e.r))
        if e.op=="S":
            assert q[-1].kind=="W" and q[-1].path==v and q[-1].a==a
            q.append(Phase("B",v,a+1))
    assert q[-1]==Phase("B",(),t.K[-1])
    assert len(set(q))==len(q)
    q += [Phase("release0",()),Phase("release1",()),Phase("chunk0",())]
    for m in range(nchunks):
        q.append(Phase("carry"+str(m),(),chunk=m))
        q.append(Phase("chunk"+str(m+1),()) if m+1<nchunks else q[0])
    return q


class Mark:
    def __init__(self,tree,events,rng,chunks,full):
        self.t=tree
        self.t0=rng.randrange(64)
        self.seed=rng.getrandbits(50)
        self.app=events
        self.N=len(events)
        self.cut=boundaries(tree,events,chunks)
        self.chunks=chunks
        self.width=WIDTH if full else 2
        self.period=3**self.width
        self.clk=[self.period-1 if full else rng.randrange(self.period)
                  for _ in range(chunks)]
        self.original=self.clk[:]
        self.inc={}
        self.offset_l={}
        self.z=[]
        self.phi=[]
        self.L={}
        self.P={}
        self.stats=Counter()
        self.r_initial={}
        for q in range(self.N):
            self.r_initial[self.key(q)]=tuple(rng.choices(range(3),k=36))
            self.phi.append(tuple(rng.choices(range(3),k=36)))
        self.r_virtual=self.r_initial.copy()

    def time(self,q):
        return (self.t0+q)%64

    def key(self,q):
        return self.time(q),self.t.level(self.app[q][0])

    def level(self,p):
        return self.t.H-len(p.path)

    def phase(self,p):
        return (p.kind,self.level(p))

    def latent(self,p):
        name=self.phase(p)
        if name not in self.P:
            n=1
            while 3**n < (name[1]+10)**3:
                n+=1
            self.P[name]=digits(1+entropy((self.seed,name))%(3**n-1),n)
        return self.P[name]

    def light(self,v):
        if v not in self.L:
            self.L[v]=entropy((v,self.seed))%3
        return (self.L[v]+self.offset_l.get(v,0))%3

    def on_path(self,p):
        # Include the dummy edge and, only at W, the local branch.
        v=p.path+(p.a,) if p.kind=="W" else p.path
        return tuple(v[:j] for j in range(len(v)+1))

    def carry(self,m):
        return int(not any(self.clk[:m]))

    def sig(self,p):
        w=self.latent(p)
        j=self.level(p)
        if p.kind in ("B","V","W") and j:
            w+=digits(p.a)
            w+=(self.light(p.path+(p.a,)) if p.a<self.t.K[j] else 0,)
            if p.kind=="W" and j>1:
                w+=digits(p.r)
        if p.chunk >= 0:
            w+=digits(self.clk[p.chunk],self.width)+(self.carry(p.chunk),)
        return w

    def record(self,q):
        return entry(self.key(q)[1],self.z[q])

    def header_and_phase(self,v,p,q,sign):
        change(v,("unit",p.kind,self.time(q)),sign)
        # Store offsets relative to all P fields having their latent values.
        write(v,("P",self.phase(p)),self.latent(p),-sign)
        scratch(v,q%2 if self.t0%2==0 else 1-q%2,self.sig(p),self.level(p),sign)

    def state(self,q):
        """Direct physical encoding, R values restored with the two pending records."""
        p=self.cut[q]
        v=dict(self.inc)
        self.header_and_phase(v,p,q,1)
        for h,a in enumerate(p.path):
            address(v,self.t.H-h,a)
        address(v,self.level(p),p.a)
        change(v,"M",-sum(self.light(f) for f in self.on_path(p)))
        for j,d in self.offset_l.items():
            change(v,("edge",j),d)
        for r in (q-1,q-2):
            if 0<=r<self.N:
                assert self.r_virtual[self.key(r)]==self.z[r]
                write(v,("R",self.key(r)),self.phi[r],-1)
                scratch(v,2+self.time(r)%4,self.record(r),self.level(p))
        r=q-3
        if 0<=r<self.N:
            assert self.r_virtual[self.key(r)]==self.z[r]
            scratch(v,6+self.time(r)%4,self.record(r),self.level(p))
        return v

    def delta(self,q,h=None):
        """A section's increment. Read only the two signatures and the specified records."""
        left,right=self.cut[q:q+2]
        v={}
        j=self.level(left)
        if q<self.N:
            e=self.app[q][0]
            j=self.t.level(e)
            l=self.light(e.v)
            if e.op=="D":
                corr=-1
            elif e.op=="C":
                corr=-1-l
            elif e.op=="U":
                corr=-1
                address(v,j-1,e.r,-1)
            else:
                corr=-1+l
                address(v,j,e.v[-1],-1)
                address(v,j,e.v[-1]+1)
            change(v,("edge",self.t.lamp(e,h)),1)
            change(v,"M",corr)
        elif q==self.N:
            address(v,self.t.H,self.t.K[-1],-1)
        elif left.chunk>=0:
            m=left.chunk
            old=self.clk[m]
            new=(old+self.carry(m))%self.period
            write(v,("clock",m),digits(old,self.width),-1)
            write(v,("clock",m),digits(new,self.width))
        for p,sign,tm in [(left,-1,self.time(q)),(right,1,self.time(q+1))]:
            change(v,("unit",p.kind,tm),sign)
            write(v,("P",self.phase(p)),self.latent(p),-sign)
            scratch(v,tm%2,self.sig(p),j,sign)
        if q<self.N:
            scratch(v,2+self.time(q)%4,self.record(q),j)
        if 0<=q-2<self.N:
            r=q-2
            scratch(v,2+self.time(r)%4,self.record(r),j,-1)
            scratch(v,6+self.time(r)%4,self.record(r),j)
            write(v,("R",self.key(r)),self.phi[r])
        if 0<=q-3<self.N:
            r=q-3
            scratch(v,6+self.time(r)%4,self.record(r),j,-1)
        return v

    def run(self):
        x=self.state(0)
        keyseen=set()
        for q in range(len(self.cut)-1):
            self.stats["changes"]+=1
            if q<self.N:
                e,g,b,k=self.app[q]
                key=self.key(q)
                if key in keyseen:
                    self.stats["reused_R"]+=1
                keyseen.add(key)
                z=add(self.r_virtual[key],self.phi[q])
                self.z.append(z)
                delta=self.delta(q,k)
                f=self.t.lamp(e,k)
                assert f in self.on_path(self.cut[q]) and f in self.on_path(self.cut[q+1])
                # The sole change of section increment at another height is
                # the coordinate of the edge increment.
                h=self.t.H if k<self.t.H else self.t.level(e)
                if h!=k:
                    v=delta.copy()
                    change(v,("edge",f),-1)
                    change(v,("edge",self.t.lamp(e,h)),1)
                    assert v==self.delta(q,h)
                    self.stats["other_height"]+=1
                self.r_virtual[key]=z
                write(self.inc,("R",key),self.phi[q])
                change(self.offset_l,f,1)
            else:
                delta=self.delta(q)
                m=self.cut[q].chunk
                if m>=0:
                    old=self.clk[m]
                    self.clk[m]=(old+self.carry(m))%self.period
                    write(self.inc,("clock",m),digits(old,self.width),-1)
                    write(self.inc,("clock",m),digits(self.clk[m],self.width))
                    self.stats["chunks"]+=1
            for coord,d in delta.items():
                change(x,coord,d)
            y=self.state(q+1)
            assert x==y,(q,set(x.items())^set(y.items()))
            if q<self.N and f:
                # Reassign the one edge increment to another ancestor edge
                # at the same height. The old M would then be inconsistent.
                fake=f[:-1]+(f[-1]^1,)
                if fake[-1]<self.t.K[self.t.H-len(f)+1]:
                    assert fake not in self.on_path(self.cut[q+1])
                    assert (y.get("M",0)+sum(self.light(v) for v in self.on_path(self.cut[q+1]))-1)%3
                    self.stats["foreign_edge_rejected"]+=1
        def number(a):
            z=0
            for x in reversed(a):
                z=z*self.period+x
            return z
        assert number(self.clk)==(number(self.original)+1)%self.period**self.chunks
        assert self.cut[0]==self.cut[-1]
        return self.stats


def run():
    rng=Random(13851)
    stats=Counter()
    for H in (1,2,3,4,6,9,16,30,68):
        t=Tree((0,)+(2,)*H)
        for _ in range(9):
            trial=t.walk(rng,rng.uniform(.52,.97) if H>6 else rng.uniform(.03,.82))
            abridged=[(e,g,b,rng.randint(g,b)) for e,g,b in trial]
            stats.update(Mark(t,abridged,rng,5,False).run())
    print("81 random schedules",dict(stats),flush=True)
    for H in (4,70):
        t=Tree((0,)+(2,)*H)
        e,g=t.root
        jobs=[]
        while True:
            d=t.level(e)
            b=g+int(g<H and e.op=='D' and (d==1 or e.v[-1]==1))
            jobs.append((e,g,b,g))
            nxt=t.after(e,b)
            if nxt is None:
                break
            e,g=nxt
        c=2048 if H==4 else 10
        print("height",H,"long ascent or full carry",dict(Mark(t,jobs,rng,c,True).run()),flush=True)
    # Let all accessible children be processed so that time wraps
    # repeatedly at the same nominal level.
    t=Tree((0,2,2,2,2,2,2,2))
    jobs=[(e,g,b,g) for e,g,b in t.walk(rng,0)]
    stats=Mark(t,jobs,rng,9,False).run()
    assert stats["reused_R"]>0
    print("uninterrupted binary tree",dict(stats),flush=True)


if __name__=="__main__":
    run()
