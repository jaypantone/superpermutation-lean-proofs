"""Exhaust the weak-guard argument on five candidate levels (roles treated abstractly).
A strength n has guards G_r for n>r, a failed attempt has n=0, and a
turn may change n by at most one. The convention n=6 also covers >6.
"""
from itertools import product

weaks=(2,3,4)
def first(x,g,r):
    return next((i for i in range(g,len(x)) if x[i]>=r),len(x)-1)

def versions(x,g):
    out=[]
    for r in weaks:
        w=first(x,g,r)
        for b in (0,6):
            y=x[:w]+(b,)+x[w+1:]
            out.append(first(y,g,6))
    return tuple(out)

def inputs(Y,g):
    """All abstract possible incoming heights and their pre-grades."""
    for h in range(g,len(Y)):
        for a in range(max(0,Y[h]-1),min(7,Y[h]+2)):
            if not a: continue
            x=Y[:h]+(a,)+Y[h+1:]
            yield h,x
        if Y[h]: break

def aligned(n):
    checks=0
    for v in product(range(7),repeat=n-1):
        y=v+(6,)
        for g in range(n):
            b=first(y,g,6)
            prep=list(inputs(y,g))
            for h,x in prep:
                assert h<=b
                if y[h]>=6:assert versions(x,g)==versions(y,g)
                for k,z in prep:
                    assert (b,b) in zip(versions(x,g),versions(z,g))
                    checks+=1
    return checks

def collide(n):
    checks=[0]*5
    for v in product(range(7),repeat=n-1):
        y=v+(6,)
        for g in range(n):
            b=first(y,g,6)
            for h,x in inputs(y,g):    # actual predecessor x
                for t in range(n):     # hypothetical predecessor z
                    for a in range(max(0,y[t]-1),min(7,y[t]+2)):
                        if t==n-1 and a<6:continue
                        z=y[:t]+(a,)+y[t+1:]
                        if t<g or t>b:
                            # Same endpoint of a prefix sum. Contributions of all
                            # common sites cancel, with no restriction on colors.
                            assert any(first(z,g,r)==first(x,g,r) and
                                h<=first(x,g,r) and not g<=t<=first(x,g,r) for r in weaks)
                            checks[0 if t<g else 1]+=1
                        elif t>h:
                            checks[2]+=1   # between chosen site and next departure
                        else:
                            if all((sum(a>=r for a in z[g:])-sum(a>=r for a in x[g:]))%3==0
                                   for r in weaks):
                                assert versions(z,g)==versions(x,g)
                                checks[3]+=1
                            else:
                                checks[4]+=1
    return checks

if __name__=='__main__':
    print("paired predecessors",aligned(5))
    print("early, late, between, equal predictions, rejected by count",collide(5))
