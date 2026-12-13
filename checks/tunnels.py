"""Enumerate all local routings, with literal base and compatibility checks.
Python 3.11+. No package dependencies. Keep assertions enabled.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb

def move(u,s):
    if s=='F':
        v=u[1:-1]+u[:1]+u[-1:]
        tail=u[1:-1]
    else:
        assert s=='S'
        v=u[-1:]+u[:-3]+u[-2:-1]+u[-3:-2]
        tail=u[-1:]+u[:-3]
    assert v[:-2]==tail
    return v

def circle(u):
    j=u.index(-1)
    return u[j:]+u[:j]

def view(u,live):
    return tuple(i for i in u if i in live)

def configurations(w):
    for a,b in combinations(range(len(w)+2),2):
        yield w[:a],w[a:b-1],w[b-1:]

def test(w,reverse=False):
    head=(-1,-2)
    a,b,x=(-3,-4,-5)
    live=set(head)|{a,b,x}
    left=head+(a,b,x)
    right=head+(b,a,x)
    seen=set()
    rows=charged=0
    for P,R,Q in configurations(w):
        u=Q+head+P+(a,)+R+(b,x)
        for i in range(len(R)+1):
            z=circle(u)
            assert z not in seen
            assert z==head+P+(a,)+R[:len(R)-i]+(b,)+R[len(R)-i:]+(x,)+Q
            assert view(z,live)==left
            seen.add(z)
            rows+=1
            charged+=2
            u=move(u,'S')
        for i in range(len(R)+1):
            z=circle(u)
            assert z not in seen
            assert z==head+P+(b,)+R[:i]+(a,)+R[i:]+(x,)+Q
            assert view(z,live)==right
            seen.add(z)
            rows+=1
            if i==len(R):
                assert u==(x,)+Q+head+P+(b,)+R+(a,)
            u=move(u,'F')
        assert u==Q+head+P+(b,)+R+(x,a)
    assert rows==2*comb(len(w)+3,3)==charged==len(seen)
    return rows

def main():
    total=cases=0
    for r in range(7):
        for w in permutations(range(r)):
            total+=test(w)
            cases+=1
    print('All outside orders through size 6:',cases,'orders,',total,'literal rows')
    for r in range(7,41):
        total+=test(tuple(range(r)))
        cases+=1
    print('Including one outside order at each further size through 40:',cases,'orders,',total,'literal rows')
    print('No overlaps or missing lifts. All heads, tails, row counts, charges and endpoints agree.')

if __name__=='__main__':
    main()

