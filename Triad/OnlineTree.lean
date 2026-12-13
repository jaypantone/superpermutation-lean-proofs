import Triad.OrderedRun

/-! Starting a tree execution from arbitrary legal top data, including
extension of any realized prefix. The oracle here actually makes the
matching move and sets the stopping height on its post-state. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker
variable {α U : Type*} {s t : ℕ} (R : Rig α U s t) (K : Arity) (H time : ℕ) (B : Latent)
  (x : Virtual R.State Entry)

def partialRun (n : ℕ) (f : Log) :=
  ∃ v : ℕ → Virtual R.State Entry, v 0=x ∧ R.Ordered K H time B f v n

variable {R K H time B x} {f : Log} {n : ℕ}
  {v : ℕ → Virtual R.State Entry} {top : Box → Prop}

theorem Ordered.progress (o : R.Ordered K H time B f v n) (a : Script K H (n+1) f)
    (ready : R.cap top (v 0).raw 8) (cover : contains K H top) :
    ∃ b z, (f n).g≤b ∧ b≤H ∧ R.Ordered K H time B (settle f n b) z (n+1) ∧
      ∀ i, i≤n → v i=z i := by
  have l := a.legal n (by omega)
  obtain ⟨y,m,h⟩ := ready_move l (v n).raw (R.issue K H time B f v n) (o.new_top a ready cover)
  let Y : Virtual R.State Entry := ⟨y,R.update K H time (f n) n (v n)⟩
  let z := Function.update v (n+1) Y
  have past : ∀ i, i≤n → v i=z i := fun i e => (Function.update_of_ne (by omega : i≠n+1) _ _).symm
  have next : z (n+1)=Y := by simp [z]
  let grade := fun i => R.static.grade y ((f n).box i)
  let b := barrier grade (f n).g H
  have hi := Nat.le_trans l.last l.high
  have hit : 6≤grade b := hit_at hi (Nat.le_trans (by decide : 6≤7) h)
  have eq : (f n).bare=(settle f n b n).bare := set_bare _ _ _ le_rfl
  refine ⟨b,z,(seek_spec _ _ _).1,seek_bound hi _,?_,past⟩
  intro i u
  by_cases e : i=n
  · subst i
    rw [next]
    constructor
    · rw [← R.bare_update K H time n eq,← past n le_rfl]
    · rw [← R.bare_move H eq,← R.issue_eq K H time B (same_settle f n b) eq past,← past n le_rfl]
      exact m
    rw [set_at]
    refine ⟨hit,?_⟩
    intro k kl kh
    by_contra! good
    exact kh.not_ge (seek_le kl (Or.inl good))
  exact o.change (same_settle f n b) past i (by omega)

theorem online_oracle (time : ℕ) (B : Latent)
    (ready : R.cap top x.raw 8) (cover : contains K H top) :
    Oracle K H (R.partialRun K H time B x) := by
  refine ⟨⟨fun _ => x,rfl,fun _ l => by omega⟩,?_,?_⟩
  · rintro n f g same ⟨v,e,o⟩
    exact ⟨v,e,o.change same (fun _ _ => rfl)⟩
  rintro n f a ⟨v,rfl,o⟩
  obtain ⟨b,z,l,h,p,q⟩ := o.progress a ready cover
  exact ⟨b,l,h,z,(q 0 (Nat.zero_le _)).symm,p⟩

theorem run (tree : Tree K H) (time : ℕ) (B : Latent)
    (ready : R.cap top x.raw 8) (cover : contains K H top) :
    ∃ n f v, Final K H (f n) ∧ v 0=x ∧ R.history K H top time B (n+1) f v := by
  obtain ⟨n,f,a,h,v,e,o⟩ := traverse tree (online_oracle time B ready cover)
  exact ⟨n,f,v,h,e,a,by rwa [e],o.online a⟩

end
end Barrier.Rig

