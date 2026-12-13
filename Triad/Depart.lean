import Triad.Journey
import Triad.FullInverse

/-! Complete a whole tree by taking the unique final turns.
Conversely a cut of a journey always has its earlier history. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad
open scoped Classical

namespace Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

theorem complete (tree : R.Whole K c x n f v) (a : Setup R.static c) :
    ∃ J : Journey R K c a, J.start=x ∧ J.n=n ∧ J.f=f ∧ J.v=v := by
  let y := R.midway x (n+1) (v (n+1))
  have ex (i : ℕ) : ∃ u, i≤length c.k → a.Path y i u := by
    by_cases h : i≤length c.k
    · obtain ⟨v,q,_⟩ := a.run y h
        (fun j l => Nat.le_trans (by decide : 1≤8) (tree.extras j (lt_of_lt_of_le l h)))
      exact ⟨v,fun _ => q⟩
    exact ⟨y,fun l => (h l).elim⟩
  choose z p using ex
  have init : z 0=y := (p _ (Nat.zero_le _)).forward .start
  have seq (i : ℕ) (h : i<length c.k) : ∃ l, a.Step i l (z i) (z (i+1)) := by
    cases p _ h with
    | step q r =>
      rw [(p _ h.le).forward q];exact ⟨_,r⟩
  exact ⟨⟨x,n,f,v,tree,z,init,seq⟩,rfl,rfl,rfl,rfl⟩

theorem exists_of (a : Setup R.static c) (q : Tree K c.H)
    (r : R.cap (topBoxes K c) x.raw 8) (t : x.time<64) :
    ∃ J : Journey R K c a, J.start=x := by
  obtain ⟨_,_,_,e⟩ := whole_exists q r t
  obtain ⟨J,p,_⟩ := complete e a
  exact ⟨J,p⟩

theorem continuation {T : ℕ} {B : Latent} {N : ℕ}
    (a : Setup R.static c) (q : Tree K c.H)
    (p : R.history K c.H (topBoxes K c) T B N f v) (t : T<64) (clk : ℕ) :
    ∃ J : Journey R K c a, J.start=⟨(v 0).raw,B,(v 0).R,clk,T⟩ ∧
      N≤J.n+1 ∧ Same f J.f N ∧ ∀ i, i≤N → v i=J.v i := by
  obtain ⟨m,g,z,h,e,l,u,b⟩ := p.extend q (covers K c)
  let y : R.StateAt := ⟨(v 0).raw,B,(v 0).R,clk,T⟩
  have first : z 0=R.virtual y := (b 0 (Nat.zero_le _)).symm
  obtain ⟨J,w,eq,d,s⟩ := complete (show R.Whole K c y m g z from ⟨t,first,h,e⟩) a
  exact ⟨J,w,by rwa [eq],by rwa [d],by rwa [s]⟩

variable (J : Journey R K c a)
theorem earlier (p : i≤J.n+1) :
    R.history K c.H (topBoxes K c) J.start.time J.start.B i J.f J.v := by
  have u := J.tree.tree
  have h : R.Ordered K c.H J.start.time J.start.B J.f J.v i :=
    fun j e => ordered_of u.2.2 j (lt_of_lt_of_le e p)
  exact ⟨u.1.trim p,u.2.1,h.online (u.1.trim p)⟩

end Journey
end
end Barrier.Rig

