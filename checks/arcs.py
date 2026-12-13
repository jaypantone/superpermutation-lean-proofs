"""Test lifted runs one interleaving at a time. The last turn stays in
the open path even when there is no matching first slide of a successor.
Gap order in the word is the reverse of the chronological order.
"""
from itertools import combinations, permutations

def arrangements(m, gaps):
    for k in combinations(range(m+gaps-1), gaps-1):
        yield tuple(y-x-1 for x,y in zip((-1,)+k,k+(m+gaps-1,)))

def F(u):
    v = u[1:-1]+u[:1]+u[-1:]
    assert u[1:-1] == v[:-2]
    return v

def S(u):
    v = u[-1:]+u[:-3]+u[-2:-1]+u[-3:-2]
    assert v[:-2] == u[-1:]+u[:-3]
    return v

def shape(g,t):
    seq=()
    left=[0]*len(t)
    right=[0]*len(t)
    r=[0]*len(t)
    fillers=0
    for i in reversed(range(len(t))):
        seq += (-1-i,)
        for j in range(3):
            seq += tuple(range(fillers,fillers+t[i][j]))
            fillers += t[i][j]
            if j==0:
                seq+=(100+2*i,)
                left[i]=len(seq)
            elif j==1:
                seq+=(101+2*i,)
                right[i]=len(seq)
                r[i]=t[i][j]
    assert len(seq)==3*len(t)+sum(map(sum,t))==g
    return seq,left,right,r

def main():
    paths=rows=over=0
    mobile=999
    for gaps,limit in ((2,6),(3,4),(4,3),(5,2)):
        for start,end in permutations(range(gaps),2):
            for m in range(limit+1):
                seen=set()
                C=gaps*3+m
                for sizes in arrangements(m,3*gaps):
                    blocks=tuple(sizes[i:i+3] for i in range(0,len(sizes),3))
                    seq,A,B,r=shape(C,blocks)
                    x,y=A[start],A[end]
                    slides=(B[end]-x)%C
                    turns=1+r[end]
                    u=seq[x:]+seq[:x]+(mobile,)
                    for q in range(slides+turns):
                        j=u.index(-gaps)
                        w=u[j:]+u[:j]
                        assert w not in seen
                        seen.add(w)
                        z=w.index(mobile)
                        gap=-1-next(a for a in reversed(w[:z]) if a<0)
                        h=w.index(-gap-1)
                        cols=tuple(a for a in w[h+1:z] if a>=100)
                        assert all(a in (100+2*gap,101+2*gap) for a in cols)
                        left=len(cols)
                        ev=(end,-2)<=(gap,-left)
                        av=(gap,-left)<=(start,-1)
                        assert (ev and av) if end<start else (ev or av)
                        assert (gap==end and left==2)==(q>=slides)
                        if q<slides:
                            assert w[:z]+w[z+1:]==seq
                            u=F(u)
                        else:
                            first=w.index(100+2*gap)
                            second=w.index(101+2*gap)
                            assert first<second<z
                            assert (w[:second]+w[second+1:z]+(w[second],)+w[z+1:])==seq
                            u=S(u)
                    d=list(seq)
                    d[y-1],d[B[end]-1]=d[B[end]-1],mobile
                    assert u==tuple(d[y:]+d[:y]+[seq[y-1]])
                    assert slides+turns==(y-x)%C+2*turns
                    potential=lambda a: C-A[a]
                    assert C+potential(start)==slides+turns+potential(end)+C*(end<start)-2*turns
                    if slides+turns>C:
                        over+=1
                    rows+=slides+turns
                    paths+=1
    assert over>0
    print("Lifted runs",paths,"literal rows",rows,"runs longer than the circumference",over)
    print("Endpoints, projection, deletion, disjointness and exact potential verified.")

if __name__=="__main__":
    main()

