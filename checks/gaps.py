from itertools import product

def keep(g):
    n=[None]*3
    for i,c in enumerate(g):
        if n[c] is None:n[c]=i
    z=[i for i in n if i is not None]
    return set(z[:2]) if len(z)>=2 else set()

def extra(g):
    return tuple((sum(1 for i,x in enumerate(g) if x==c)%2,
                  sum(i+1 for i,x in enumerate(g) if x==c)%2) for c in range(3))

def step_labels(g):
    H=keep(g)
    seen=set()
    for i in range(len(g)):
        h=g[:i]+g[i+1:]
        J={j+int(j>=i) for j in keep(h)}
        before=set(range(len(g)))-H
        after=set(range(len(g)))-J-{i}
        s=frozenset(before-after),frozenset(after-before)
        assert sum(map(len,s))==1
        key=(s,i%2,extra(h))
        assert key not in seen,(g,i,h)
        seen.add(key)
    return len(g)

if __name__=='__main__':
    for n in range(1,11):
        print(n,sum(step_labels(g) for g in product(range(3),repeat=n)),flush=True)
