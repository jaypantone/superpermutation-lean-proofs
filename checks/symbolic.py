"""Look for a counterexample to the interval arguments of the barrier paper.

Requires z3-solver. All heights, grades, positions and array indices are symbolic
integers. There is no finite maximum tree height or finite search over arrays.
Every first() premise uses a *subset* of its defining inequalities. Proving
inconsistency from just those instances suffices for the full definition.
The script also requires a model of every set of premises to test nonvacuity.

This is a solver check of the stated implications, not of their application to
the physical construction or the entire paper.
"""
from z3 import (Int, Ints, IntSort, If, Bool, And, Or, Not, Implies, Solver,
                Store, Array, Function, sat, unsat, get_version_string)


def prove(name, facts, goal):
    s = Solver()
    s.set(timeout=15000)
    s.add(*facts)
    a = s.check()
    if a != sat:
        raise RuntimeError(f"{name}: premises {a}")
    s.add(Not(goal))
    a = s.check()
    if a != unsat:
        raise RuntimeError(f"{name}: {a}\n" + (str(s.model()) if a == sat else s.reason_unknown()))
    print("no counterexample:", name, flush=True)


def flag(p):
    return If(p, 1, 0)


def near(a, b):
    return And(a <= b+1, b <= a+1)


def edit_bound():
    # Values of the two success-count functions at their two minimizers.
    aa, ab, ba, bb = Ints("aa ab ba bb")
    prove("grade changes by at most one",
          [near(aa, ab), near(ba, bb), aa <= ba, bb <= ab], near(aa, bb))
    a, b, c, d = Ints("a b c d")
    prove("one common weak threshold for two edits", [near(a, b), near(c, d)],
          Or(*[And((a >= r) == (b >= r), (c >= r) == (d >= r)) for r in (2,3,4)]))
    prove("one common weak threshold at a shared target", [near(a, b), near(a, c)],
          Or(*[(b >= r) == (c >= r) for r in (2,3,4)]))


# g is the first permitted height. b is the actual post-turn barrier.
# h is the actual matching height and t is a proposed alternative.
H, g, b, h, t, r, v, w, j, f = Ints("H g b h t r v w j f")
Y = Array("post", IntSort(), IntSort())
x, z = Ints("x z")
X0 = Store(Y, h, x)  # actual predecessor
X1 = Store(Y, t, z)  # hypothetical predecessor
check_at = [g, h, t, b, v, w, j, f, H]


def first(at, prop):
    return [at >= g, at <= H, prop(at)] + [
        Implies(And(g <= i, i < at), Not(prop(i))) for i in check_at]


def first_or_top(at, prop):
    return [at >= g, at <= H, Or(at == H, prop(at))] + [
        Implies(And(g <= i, i < at), Not(prop(i))) for i in check_at]


def common():
    return [1 <= g, g <= h, h <= H, 1 <= t, t <= H, Y[H] >= 7,
            near(x,Y[h]), near(z,Y[t]), x >= 0, z >= 0, 2 <= r, r <= 4,
            *first(b,lambda i:Y[i] >= 6),
            *[Implies(And(g <= i, i < h), X0[i] == 0) for i in check_at]]


def align():
    # One history with a weak bit unchanged at its actual move.
    facts = common() + [(X0[h] >= r) == (Y[h] >= r),
                        *first(v,lambda i:X0[i] >= r),
                        *first(w,lambda i:Y[i] >= r)]
    # Even if v and w were different, use the actual post-bit at w.
    facts += first_or_top(f,lambda i:If(i == v, Y[w] >= 6, X0[i] >= 6))
    prove("aligned forecast and actual barrier", facts, And(v == w, b == f, h <= w))


def outside():
    # The common weak bit at h is guaranteed by the edit bound.
    facts = common() + [(X0[h] >= r) == (X1[h] >= r),
                        *first(v,lambda i:X0[i] >= r),
                        *first(w,lambda i:X1[i] >= r)]
    # P(u) stands for the sum on [g,u] in the target. The two preimages
    # subtract 1 exactly when their site is in this interval.
    P = Function("P", IntSort(), IntSort())
    p0 = P(v)-flag(And(g <= h, h <= v))
    p1 = P(w)-flag(And(g <= t, t <= w))
    for position, cond in [("before start", t < g), ("after barrier", t > b)]:
        prove("prefix rejects " + position, facts+[cond],
              And(v == w, h <= v, v <= b, (p0 - p1) % 3 != 0))


def inside():
    # Only differences of counts matter. Their common post-value is arbitrary.
    def same_count(i):
        d0 = flag(X0[h] >= i)-flag(Y[h] >= i)
        d1 = flag(X1[t] >= i)-flag(Y[t] >= i)
        return (d0-d1) % 3 == 0

    facts = common() + [g <= t, t <= h, *[same_count(i) for i in (2,3,4)],
                        *first(v,lambda i:X0[i] >= r),
                        *first(w,lambda i:X1[i] >= r)]
    delta = Bool("delta")
    agree = If(j == v,delta,X0[j] >= 6) == If(j == w,delta,X1[j] >= 6)
    prove("equal counts force identical predictions at every position",
          facts, And(v == w, h <= v, (X0[h] >= r) == (X1[h] >= r), agree))


def replay():
    # At a ready finish, do not read the matching section. Any possible
    # discrepancy in its readiness is at the first weak hit.
    delta = Bool("delta")
    facts = common() + [h == b, *first(v,lambda i:X0[i] >= r),
                        *first(w,lambda i:Y[i] >= r)]
    prove("replay may keep post-readiness at the barrier", facts,
          And(v == b, w == b, (X0[j] >= r) == (Y[j] >= r),
              If(j == v,delta,X0[j] >= 6) == If(j == w,delta,Y[j] >= 6)))
    # Simulate the two-record release on an arbitrary coordinate.
    old0, old1, pred0, pred1, rec0, rec1, new, change = Ints(
        "old0 old1 pred0 pred1 rec0 rec1 new change")
    facts = [rec0 == (old0+pred0) % 3, rec1 == (old1+pred1) % 3]
    prove("unchanged old register and record identify prediction",
          facts+[old0 == old1, rec0 == rec1], (pred0-pred1) % 3 == 0)
    prove("forced receipt identifies the actual retired increment",
          facts+[new == rec0, new == (old0+change) % 3], (change-pred0) % 3 == 0)


if __name__ == "__main__":
    print("Z3",get_version_string(), flush=True)
    edit_bound()
    align()
    outside()
    inside()
    replay()
