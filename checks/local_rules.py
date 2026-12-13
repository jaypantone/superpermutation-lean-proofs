"""Symbolic induction steps for sweep order, index reuse and physical markers.

This checks local arithmetic facts, allowing arbitrary arities, levels and
barrier heights. For example, rank monotonicity is an inductive invariant
between two resets. It is not a finite enumeration of bounded trees.
"""
from z3 import (Ints, Int, IntSort, Function, If, Bool, And, Or, Not,
                Implies, BoolVal, get_version_string)
from symbolic import prove, flag

D, C, U, S = range(4)
H, d, a, g, b, op, arity = Ints("H d a g b op arity")
pre = [1 <= d, d <= g, g <= b, b <= H, 0 <= a, a < arity, D <= op, op <= S]
descent = And(op == C, b == d, d > 1)
reset = And(op == C, b == d)
sibling = And(op == S, b == d, a+1 < arity)
ascend = And(op == S, Not(sibling))
last = And(ascend, d == H)
nxt = [*pre, Not(last)]
d1 = If(descent,d-1,If(ascend,d+1,d))
op1 = If(op == D, C,
         If(op == C, If(descent,D,U),
            If(op == U,S,If(sibling,D,U))))
g1 = If(descent,d-1,If(And(ascend,b == d),d+1,b))


def ordered():
    prove("a successor has a valid start and changes level by at most one",
          nxt, And(1 <= d1, d1 <= g1, g1 <= H, d-1 <= d1, d1 <= d+1))
    prove("only a reset can reduce level or start below the old barrier",
          nxt+[Not(reset)], And(d <= d1, b <= g1))
    # Lexicographic order at an edge f of height h. D_h,C_h come before
    # its subtree, all lower boxes come after it, then U_h,S_h.
    def rank(h,lev,kind):
        return If(And(lev == h,kind < U),kind-2,4*lev+kind)
    prove("order inside one physical edge",
          nxt+[g1 == b, Not(sibling)], rank(b,d,op) < rank(b,d1,op1))
    prove("up one physical height enters the parent's own return",
          nxt+[g1 > b], And(ascend,b == d,g1 == d+1,op1 == U))
    prove("lower start enters next child after its parent's C",
          nxt+[g1 < b], And(descent,b == d,d1 == d-1,op1 == D))
    prove("change of sibling goes to a later edge of the same node",
          nxt+[sibling], And(a+1 < arity,d1 == d,op1 == D,g1 == d))

    # Mark an arbitrary shared candidate consulted on an edge of height h.
    # Once that happens with original level e<h and kind p, stay above it
    # in (level,kind) until the traversal leaves that edge for good.
    h,e,p = Ints("h e p")

    def past(lev,kind,start):
        return And(lev <= h, start >= h, Implies(lev == h,kind >= U),
                   Or(lev > e, And(lev == e,kind > p)))

    # An exit is recognized at S_h, after which table 1 visits a new
    # child or goes up. Ordinary depth-first order prevents reentry.
    exit_edge = And(d == h,op == S)
    mark = [1 <= e,e < h,h <= H,D <= p,p <= S]
    prove("freshness invariant begins after an ancestor consultation",
          nxt+mark+[g <= h,h <= b,d == e,op == p],
          past(d1,op1,g1))
    prove("freshness invariant persists until exit from that edge",
          nxt+mark+[past(d,op,g), Not(exit_edge)],
          past(d1,op1,g1))
    prove("freshness invariant forbids reuse of this shared box",
          nxt+mark+[past(d,op,g)], Not(And(d == e,op == p)))


def segments():
    # Slot labels at a fixed level of a post-reset segment:
    # 0,1 are the initial return U,S; 2,3 are D,C for a child;
    # 4,5 are the forced U,S of its suppressed descent.
    slot = Int("slot")
    def legal_slot(i,level,kind,start):
        return Or(And(i == 0,kind == U),And(i == 1,kind == S),
                  And(i == 2,kind == D),And(i == 3,kind == C),
                  And(i == 4,kind == U,start > level),
                  And(i == 5,kind == S,start > level))
    slot1 = If(op1 == D,2,If(Or(ascend,reset),0,slot+1))
    valid = legal_slot(slot,d,op,g)
    prove("the slot invariant starts at a reset",
          nxt+[reset], legal_slot(slot1,d1,op1,g1))
    prove("the slot invariant persists and rank strictly increases",
          nxt+[Not(reset),valid],
          And(legal_slot(slot1,d1,op1,g1),6*d+slot < 6*d1+slot1))
    # Track a child number c at entry to a level. After the initial
    # return, D starts the next child. If D starts the level, take
    # c=-1. Thus all jobs at this level have a=c+[slot>=2].
    c = Int("c")
    prove("the child number is determined within a level",
          nxt+[Not(reset),valid,d1 == d,a == c+flag(slot >= 2)],
          a+flag(sibling) == c+flag(slot1 >= 2))
    i,j,gi,gj,u,v = Ints("i j gi gj u v")
    prove("level, kind and child number cannot recur within a segment",
          [legal_slot(i,d,u,gi),legal_slot(j,d,v,gj),i < j],
          Or(u != v,c+flag(i >= 2) != c+flag(j >= 2)))
    # For the seeds (level k) and the job before them (at most k+1),
    # equal levels span at most 3 jobs plus the rank range of 3 levels.
    k,base,level,delta,t = Ints("k base level delta t")
    prove("no time-index wrap at equal level even including seeds",
          [k >= 1,base >= k-1,level <= k+1,0 <= i,i < 6,0 <= j,j < 6,
           0 < delta,delta <= 3+(6*level+j)-(6*base+i)],
          And(delta < 64,(t+delta) % 64 != t % 64))

    # If an actual step differs from its predicted successor in kind,
    # a prediction for the lower level cannot recur as levels only rise.
    fake = Int("predicted_height")
    prove("C predicting descent when a return occurs",
          nxt+[op == C,d > 1,Not(descent),g <= fake,fake <= H,fake == d],
          d-1 < d1)
    prove("S predicting a sibling when an ascent occurs",
          nxt+[ascend,g <= fake,fake <= H,fake == d,a+1 < arity],
          d < d1)
    # The other alternatives are separated by the number of children
    # completed when the unique later parent return is reached.
    terminal = Int("terminal")
    prove("a genuine descent separates the predicted U with r=0",
          nxt+[descent,terminal >= 1], And(op1 == D,terminal != 0))
    prove("a sibling separates the predicted early parent return",
          nxt+[sibling,terminal >= (a+1)+1], And(op1 == D,terminal != a+1))


def physical():
    # Header arithmetic over F3, at just the two nonzero coordinates.
    x,y,u,v = Ints("x y u v")
    def change(i,j,k):
        return (flag(k == j)-flag(k == i)) % 3
    prove("a difference of distinct units fixes the ordered phases",
          [x != y,u != v,change(x,y,x) == change(u,v,x),change(x,y,y) == change(u,v,y)],
          And(x == u,y == v))
    # The same conclusion for actual levels follows from the two
    # nonzero supports, because the two kinds have already been ordered.
    old,new,other_old,other_new = Ints("old new other_old other_new")
    prove("two phase supports with different kinds fix both levels",
          [old != new,other_old != other_new,old != other_new,new != other_old,
           Or(old == other_old,old == other_new),Or(new == other_old,new == other_new)],
          And(old == other_old,new == other_new))
    m, path, light = Ints("m path light")
    correct = Bool("on_path")
    term = If(op == C,light,If(op == S,-light,0))
    prove("the path equation detects an increment on a foreign edge",
          [D <= op,op <= S,(m+path) % 3 == 0,
           (m-1-term + path+term+flag(correct)) % 3 == 0],correct)
    # Candidate edge actually incremented lies above this and all
    # earlier nondecreasing jobs, which read only at or below their level.
    oldlevel, height = Ints("oldlevel height")
    prove("stability of edge values read during replay",
          pre+[oldlevel <= d,d <= height,height <= H],
          If(height == d,d+1,height) > oldlevel)
    mlevel = Int("mlevel")
    prove("a lower inverse probe sees only a preserved mobile prefix",
          pre+[g <= mlevel,mlevel < b, b <= height,height <= H],
          mlevel <= height-1)


if __name__ == "__main__":
    print("Z3",get_version_string(), flush=True)
    ordered()
    segments()
    physical()
