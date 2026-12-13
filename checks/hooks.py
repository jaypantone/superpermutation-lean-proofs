"""An independent finite check of the sixteen-letter extension. Python 3.11+."""
from itertools import product
from random import Random
from math import gcd

F = range(4)
LABELS = range(16)
hook = "FFSFFSF"
def times(a,b):
    # alpha^2 = alpha+1
    return (a if b&1 else 0) ^ ((0,2,3,1)[a] if b&2 else 0)
def vector(t,u):
    a,b = divmod(u,4)
    return t*16 + times(t,times(2,b))*4 + times(t,a^b)
def point(t,u):
    return u ^ vector(t,u)

line = {point(t,u): u for t in F for u in LABELS}
assert len(line)==64
for t in F:
    z = 0
    for u in LABELS:
        z ^= vector(t,u)
    assert not z
for u,v,t,s,r in product(LABELS,LABELS,F,F,F):
    if u == v:
        continue
    assert not s or line[point(t,u)^vector(s,v)] != u
    assert line[point(t,u)^vector(r,u)^vector(s,v)] != v
print("64 points. All nonparallel and two-coordinate tests passed.")

# The order of x and y, followed by their offsets from the old slot i of y.
def classify(j):
    if j < 0:
        return ("xy",j,0)
    if j >= 7:
        return ("yx",j-5,2)
    return [("xy",0,0),("yx",0,0),("yx",1,0),("yx",1,1),
            ("xy",1,1),("xy",1,2),("xy",2,2)][j]
patterns = {}
for t in range(-1,9):
    o,dx,dy = classify(t)
    k = o,dx-dy,dy%4
    assert k not in patterns
    patterns[k] = t
print("The ten positions near a pair have distinct local codes.")

def normalized(order,slots):
    return sumcode((a,slots[a]+2*i) for i,a in enumerate(order))
def sumcode(data):
    z = 0
    for a,b in data:
        z ^= vector(b%4,a)
    return z

def checkpoint(m,x,slots):
    y = min(slots)
    assert y != x and len(slots)==15
    order = sorted(slots,key=lambda a:(slots[a]-slots[y])%m)
    p = dict(slots)
    p[x] = p[y]
    if line[normalized([y,x]+order[1:],p)] != x:
        return None
    words = {s:a for a,s in slots.items()}
    B = []
    for j in range(m):
        i = (slots[y]+j)%m
        B.append(16+i)
        if (i+1)%m in words:
            B.append(words[(i+1)%m])
    return bytes(B+[x])

def rotate(w):
    i=w.index(16)
    return w[i:]+w[:i]
def code(m,w):
    # Decode as if the indicated mobile x were already known. Then verify
    # that it is the unique choice and restore its checkpoint.
    v = rotate(w)
    p = {}
    order = []
    n = 0
    for a in v:
        if a < 16:
            order.append(a)
            p[a] = n%m
        else:
            assert a == 16+n
            n += 1
    near = [(a,b) for a,b in zip(order,order[1:]+order[:1]) if (p[b]-p[a])%m<=1]
    if not near:
        X = line[normalized(order,p)]
        i = order.index(X)
        A = order[i-1]
        j = (p[X]-p[A])%m
        offset = j
        origin = A
    else:
        assert len(near)==1
        result = []
        a,b = near[0]
        r = order.index(a)
        rest = (order+order)[r+2:r+16]
        for X,Y in [(a,b),(b,a)]:
            dx = (p[X]-p[Y]+1)%m-1
            o = "xy" if X==a else "yx"
            for s in range(3):
                key = (o,dx,s)
                if key not in patterns:
                    continue
                q = dict(p)
                q[Y] = (p[Y]-s)%m
                if line[normalized([X,Y]+rest,q)] == X:
                    result.append((X,Y,q,patterns[key],rest))
        assert len(result)==1
        X,Y,p,t,rest = result[0]
        order = [Y]+rest
        if t < 7:
            origin = rest[-1]
            offset = (p[Y]-p[origin])%m + t
        else:
            origin = Y
            p[Y] = (p[Y]+2)%m
            offset = t-7
    del p[X]
    y0 = min(p)
    order = sorted(p,key=lambda a:(p[a]-p[y0])%m)
    j = order.index(origin)
    for a in order[1:j+1]:
        p[a] = (p[a]-2)%m
    assert checkpoint(m,X,p) is not None
    return X,p,origin,offset

def test_contour(m,x,p,seen):
    B = checkpoint(m,x,p)
    start = B
    y0 = min(p)
    total = charge = 0
    for lap in range(m//2):
        assert B==checkpoint(m,x,p)
        order = sorted(p,key=lambda a:(p[a]-p[y0])%m)
        prev = y0
        q = dict(p)
        for y in order[1:]+[y0]:
            gap = (q[y]-q[prev])%m
            assert gap >= 5
            for offset,step in enumerate('F'*gap+hook):
                C = rotate(B)
                assert C not in seen
                seen.add(C)
                assert code(m,C)==(x,p,prev,offset)
                if step == 'F':
                    D = B[1:-1]+B[:1]+B[-1:]
                    tail = B[1:-1]
                else:
                    D = B[-1:]+B[:-3]+B[-2:-1]+B[-3:-2]
                    tail = B[-1:]+B[:-3]
                    charge += 2
                assert D[:-2]==tail
                total += 1
                B = D
            q[y] = (q[y]+2)%m
            prev = y
        p = q
    assert B==start
    assert total==(m//2)*(m+77) and charge==(m//2)*60
    assert (charge-total)%(m+15)==15
    assert gcd(charge-total,m+15)<=15
    return total

def main():
    rng = Random(20261213)
    count=0
    for m in [128,140,156,180]:
        seen=set()
        for x in LABELS:
            while True:
                v = [y for y in LABELS if x!=y]
                rng.shuffle(v)
                extra = [0]*15
                for _ in range(m-120):
                    extra[rng.randrange(15)] += 1
                start = rng.randrange(m)
                slots={}
                for a,g in zip(v,extra):
                    slots[a]=start
                    start = (start+8+g)%m
                if checkpoint(m,x,slots) is not None:
                    break
            count += test_contour(m,x,slots,seen)
        print("m =",m,"checks of full rows, local decoding and checkpoint recovery =",len(seen))
    print("64 complete contours.",count,"rows tested. All tests passed.")
if __name__ == "__main__":
    main()

