"""Literal tests for transport, completion and spelling in section 2.

Rows are (base, satellite, visibility). Bytes are letters, not text.
Test all local replacement paths through size 40. Then construct actual
words and compare their permutation windows with the complete target set.
"""
from math import factorial, gcd
from itertools import permutations
from collections import Counter


def rot(w,i):
    i%=len(w)
    return w[i:]+w[:i]


def circle(w):
    return rot(w,w.index(min(w)))


def insert(w,j,z):
    return w[:j]+bytes([z])+w[j:]


def head(r):
    return r[0][:-2]


def tail(r):
    return rot(r[0],r[2]+1)[:-2]


def verify(listing,cycle):
    assert listing
    for x,y in zip(listing,listing[1:]+listing[:int(cycle)]):
        assert tail(x)==head(y)
    for w,s,v in listing:
        assert 0<v<=len(w) and s not in w and len(set(w))==len(w)


def spell(row):
    w,s,v=row
    t=bytes([s])
    out=w+t+w
    for i in range(1,v):
        out+=w[i-1:i]+t+rot(w,i)
    assert out[:len(w)-2]==head(row) and out[-(len(w)-2):]==tail(row)
    assert len(out)==(len(w)+2)*v+len(w)-1
    return out


def word(contour):
    verify(contour,True)
    buf=bytearray(head(contour[0]))
    h=len(buf)
    for row in contour:
        piece=spell(row)
        assert buf[-h:]==piece[:h]
        buf.extend(piece[h:])
    assert buf[-h:]==buf[:h]
    return bytes(buf)


def charge(rows):
    return sum(len(w)-v for w,s,v in rows)


def path(row,j,z,final):
    w,s,v=row
    m=len(w)
    assert 0<=j<m-1 and v in (m,m-2)
    def I(k):
        return insert(w,k,z),s,v+1
    if v==m:
        a=[I(j)]
        if not j:
            a.append(I(m-1))
    elif j<m-2:
        a=[I(j)]
    elif not final:
        a=[I(j),(rot(w,m-1)+bytes([z]),s,m-1)]
    else:
        a=[(insert(w,m-2,z),s,m-2),
           (rot(w,m-2)+bytes([s]),z,m+1),
           (rot(w,m-1)+bytes([s]),z,m+1),
           (insert(w,m-1,z),s,m-2)]
    k=(j+m-v-1)%(m-1)
    verify(a,False)
    assert head(a[0])==insert(head(row),j,z)
    assert tail(a[-1])==insert(tail(row),k,z)
    return k,a


def local(m,q):
    w=bytes(range(m))
    r=w,m+1,m-q
    def collect(final):
        return [row for j in range(m-1) for row in path(r,j,m,final)[1]]
    ordinary=collect(False)
    assert charge(ordinary)==m*q
    assert Counter(circle(row[0]) for row in ordinary)==Counter(
        circle(insert(w,j,m)) for j in range(m))
    final=collect(True)
    assert len(final)==m+q
    actual=Counter()
    for a,b,c in final:
        piece=spell((a,b,c))
        achieved={piece[i:i+m+2] for i in range(len(piece)-m-1)}
        for i in range(c):
            seq=rot(a,i)+bytes([b])
            for j in range(m+2):
                assert rot(seq,j) in achieved
            actual[circle(seq)]+=1
    wanted=Counter(circle(insert(insert(w,i,m+1),j,m))
                   for i in range(m) for j in range(m+1))
    assert actual==wanted and len(wanted)==m*(m+1)
    return sum(actual.values())


def advance(contour,z,final):
    verify(contour,True)
    ports=len(contour[0][0])-1
    unvisited=set(range(ports))
    produced=[]
    while unvisited:
        start=min(unvisited)
        p=start
        out=[]
        while True:
            unvisited.remove(p)
            for row in contour:
                p,part=path(row,p,z,final)
                out+=part
            if p==start:
                break
        verify(out,True)
        produced.append(out)
    assert gcd(ports,charge(contour)-len(contour))==len(produced)
    return produced


def coverage(text,n):
    expected={bytes(p) for p in permutations(range(n))}
    for j in range(len(text)-n+1):
        expected.discard(text[j:j+n])
    assert not expected,(n,len(text),len(expected))
    return len(text)


def orders(m):
    for rest in permutations(range(1,m)):
        yield bytes((0,)+rest)


def F3(n):
    return sum(factorial(n-i) for i in (0,1,2))


def joined_charts(n):
    h=n-3
    out=bytearray()
    for d in orders(h):
        con=[(rot(d,j)+bytes([h]),n-1,h+1) for j in range(h)]
        lifts=advance(con,h+1,True)
        assert len(lifts)==h
        charts=[[(rot(w,i)+bytes([h+1]),sat,h+2) for i in range(h+1)]
                for w,sat,_ in con]
        def inventory(groups):
            return Counter((circle(w),sat,v) for rows in groups for w,sat,v in rows)
        assert inventory(charts)==inventory(lifts)
        for j,chart in enumerate(charts):
            y=rot(d,j)
            piece=word(chart)
            assert piece[:h]==piece[-h:]==y
            if j:
                assert out[-(h-1):]==piece[:h-1]
                piece=piece[h-1:]
            out.extend(piece)
    assert len(out)==F3(n)+(2*h-1)*factorial(h-1)
    return coverage(bytes(out),n)


def excess(k,n):
    # A redundant family containing a whole orbit for each starting
    # order. Its extra rows and their charges must all be counted.
    cons=[]
    for j,w in enumerate(orders(k)):
        start=w
        co=[]
        short=j%2
        for _ in range(k-1):
            co.append((w,n-1,k-2*short))
            w=w[-1:]+w[:-3]+w[-2:-1]+w[-3:-2] if short else w[1:-1]+w[:1]+w[-1:]
        assert w==start
        cons.append(co)
    assert sum(map(len,cons))==(k-1)*factorial(k-1)
    for z in range(k,n-2):
        cons=[piece for inp in cons for piece in advance(inp,z,False)]
    h=n-3
    assert sum(map(len,cons))==(k-1)*factorial(h)
    q=sum(map(charge,cons))
    final=[piece for inp in cons for piece in advance(inp,n-2,True)]
    text=b"".join(map(word,final))
    assert len(text)==(k-1)*F3(n)+q+h*len(final)
    return coverage(text,n)


if __name__=="__main__":
    print("local target classes",sum(local(m,q) for m in range(3,41) for q in (0,2)))
    for n in range(5,10):
        print("joined full charts",n,"letters, length",joined_charts(n),flush=True)
    for k,n in ((3,6),(4,7),(4,8),(5,8)):
        print("charged contours with extras",k,"to",n,"letters, length",excess(k,n),flush=True)
