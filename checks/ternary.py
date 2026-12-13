"""Exact checks of the matching lemma, including the condition on every unused edge."""
from itertools import product
from math import comb
from sys import argv

def suffix(w, c):
    """First index of the longest admissible suffix, or len(w)."""
    a = [0, 0, 0]
    a[c] = -1
    h = len(w)
    for i in reversed(range(len(w))):
        a[w[i]] += 1
        if a[0] == a[1] == a[2]:
            h = i
    return h

def index(w, c, inverse=False):
    """First free 1 on the left, or last free 0 on the right. None means no edge."""
    h = suffix(w, c)
    if h == len(w):
        return None
    one = (c-1) % 3 if inverse else c
    zero = (one+1) % 3
    stack = []
    last = None
    for i in range(h, len(w)):
        if w[i] == one:
            stack.append(i)
        elif w[i] == zero:
            if stack:
                stack.pop()
            else:
                last = i
    return last if inverse else stack[0]

def check(t):
    edges = covered = 0
    # Cyclic relabelling lets us take c=0 throughout.
    for w in product(range(3), repeat=t):
        p = index(w, 0)
        assert (p is None) == (index(w, 0, True) is None)
        if p is not None:
            covered += 1
            assert w[p] == 0
        for i, m in enumerate(w):
            if m:
                continue
            edges += 1
            z = w[:i] + (1,) + w[i+1:]
            q = index(z, 1, True)
            assert (p == i) == (q == i), (w, i, p, q)
            if p is None or p > i:
                assert q is None or q > i, (w, i, p, q)
    return covered, edges

def first_hits(k):
    """Exact probabilities have denominators 3^(3j+1)."""
    hits = []
    for j in range(k+1):
        u = comb(3*j+1, j+1) * comb(2*j, j)
        for i, v in enumerate(hits):
            m = j-i
            u -= v * comb(3*m, m) * comb(2*m, m)
        hits.append(u)
    return hits

if __name__ == '__main__':
    maximum = int(argv[1]) if len(argv) > 1 else 10
    H = first_hits(maximum//3)
    total = 0
    for t in range(1, maximum+1):
        covered, edges = check(t)
        exact = sum(x * 3**(t-1-3*i) for i,x in enumerate(H) if 3*i+1 <= t)
        assert exact == covered
        print(f't={t:2d} matched {covered}/{3**t}, checked {edges} edges')
        total += edges
    print(f'{total} directed edges checked with one incoming color fixed')
