import Arrow.Circle
import Arrow.Translate
import Round4.SameShapeRows

variable [Wave.Plan]

namespace Arrow
open CoefficientTwoPrecision FiniteRoles BatchPrefixes Radius PhysicalJointStates
open Round4.Catalogue Round4.PeriodicRepair Round4.RendererRanks
variable {M k d r h : ℕ} [NeZero M] {α : Type} [DecidableEq α]

abbrev running {C : Type} (hk : Sized k) (p : Clock (k+1) M) (n : ℕ) (A : Role k ≃ C) :=
  FiniteRoles.execute ((p.word hk).take n) (state A (p.phase 0))

theorem separate (deep : 3≤M) (hk : Sized k) (p q : Clock (k+1) M)
    (n m : ℕ) (hn : n<(p.word hk).length) (hm : m<(q.word hk).length)
    (A B : Role k ≃ Fin (k+1)) (odd : Odd (k+1))
    (head : A none=B none) (parity : Equiv.Perm.sign (circlePerm A)=Equiv.Perm.sign (circlePerm B))
    (j : Fin k)
    (names : ∀ i, i≠j → running hk p n A (some i)=running hk q m B (some i))
    (agree : ∀ i, i≠j →
      ((n/k:ℕ):ZMod M)+(prefixPhases (p.batches hk) n i).toNat=
      ((m/k:ℕ):ZMod M)+(prefixPhases (q.batches hk) m i).toNat) :
    A=B ∧ ∀ (a : Pace (k+1) M) (u v : Fin ((k+1)/period)),
      Follows a u p → Follows a v q → u=v := by
  let x := prefixPhases (p.batches hk) n
  let y := prefixPhases (q.batches hk) m
  let F := running hk p n A
  obtain ⟨e,eq⟩ := delta_at deep hk p q n m hn hm j agree
  have condition (z) (nz : z≠F none) (miss : z≠F (some j)) : pos A z=pos B z+e := by
    obtain ⟨l,rfl⟩ := F.surjective z
    cases l with
    | none => exact (nz rfl).elim
    | some i =>
      have ne : i≠j := fun d => miss (by rw [d])
      have first := p.position hk A n hn i
      have last := q.position hk B m hm i
      change pos A (F (some i))+(p.phase (n/k+(x i).toNat):ZMod (k+1))=_ at first
      change pos B (running hk q m B (some i))+(q.phase (m/k+(y i).toNat):ZMod (k+1))=_ at last
      rw [← names i ne] at last
      rw [← eq i ne]
      change pos A (F (some i))=pos B (F (some i))+((q.phase (m/k+(y i).toNat):ZMod (k+1))-p.phase (n/k+(x i).toNat))
      rw [← add_sub_assoc,show pos B (F (some i)) + (q.phase (m/k+(y i).toNat):ZMod (k+1)) = _ from last,← first,add_sub_cancel_right]
  obtain ⟨same,zero⟩ := anchored A B odd head parity e _ _ (F.injective.ne (by simp)) condition
  refine ⟨same,?_⟩
  intro a u v left right
  have kp : 0<k := by have := hk.big; omega
  have tt := BatchTime.batch_time_lt kp _ (p.orders hk) (p.length_batches hk) n hn
  have ss := BatchTime.batch_time_lt kp _ (q.orders hk) (q.length_batches hk) m hm
  have witness : ∃ i : Fin k, i≠j := by
    have := hk.big
    by_cases h : j.val=0
    · exact ⟨⟨1,by omega⟩,by intro d; have := congrArg Fin.val d; simp at this; omega⟩
    · exact ⟨⟨0,by omega⟩,by intro d; exact h (congrArg Fin.val d.symm)⟩
  obtain ⟨i,ne⟩ := witness
  have hx : n/k+(x i).toNat≤M := by cases x i <;> simp <;> omega
  have hy : m/k+(y i).toNat≤M := by cases y i <;> simp <;> omega
  exact lane left right hx hy (by rw [Nat.cast_add,Nat.cast_add]; exact agree i ne)
    (sub_eq_zero.mp ((eq i ne).trans zero)).symm

theorem same_rows (deep : 3≤M) (hk : Sized (d+2)) (p q : Clock (d+2+1) M)
    (n m : ℕ) (hn : n<(p.word hk).length) (hm : m<(q.word hk).length)
    (A B : Role (d+2) ≃ Fin (d+3)) (odd : Odd (d+3))
    (head : A none=B none) (parity : Equiv.Perm.sign (circlePerm A)=Equiv.Perm.sign (circlePerm B))
    (F G : Frame α d M) (raw : RawGeometry r h F.shape)
    (bg : G.bg=F.bg) (shape : G.shape=F.shape) (embed : Fin (d+3) ↪ α)
    (labels : ∀ l, F.label l=embed (running hk p n A (reverseRoles (d+2) l)))
    (labels' : ∀ l, G.label l=embed (running hk q m B (reverseRoles (d+2) l)))
    (time : F.shift=((n/(d+2):ℕ):ZMod M)) (time' : G.shift=((m/(d+2):ℕ):ZMod M))
    (bits : ∀ i, F.phase i=prefixPhases (p.batches hk) n i.rev)
    (bits' : ∀ i, G.phase i=prefixPhases (q.batches hk) m i.rev)
    (eq : F.literal.IsRotated G.literal) :
    A=B ∧ ∀ (a : Pace (d+3) M) (u v : Fin ((d+3)/period)),
      Follows a u p → Follows a v q → u=v := by
  let U := running hk p n A
  let V := running hk q m B
  let j := (U.symm (V none)).getD ⟨0,by omega⟩
  have outside (i : Fin (d+2)) (ne : i≠j) : U (some i)=V (some i) ∧
      F.shift+(F.phase i.rev).toNat=G.shift+(G.phase i.rev).toNat := by
    have private_ : U (some i)≠V none := by
      intro hit; have key : U.symm (V none)=some i := U.symm_apply_eq.mpr hit.symm
      exact ne (by simp [j,key])
    obtain ⟨l,hit⟩ := V.surjective (U (some i))
    cases l with
    | none => exact False.elim (private_ hit.symm)
    | some l =>
      have e : ((reverseRoles (d+2)).trans U) (some i.rev)=((reverseRoles (d+2)).trans V) (some l.rev) := by simpa using hit.symm
      obtain ⟨slots,heights⟩ := matched_height F G raw (by have := hk.big; omega) bg shape embed _ _ labels labels' eq i.rev l.rev e
      have sl : i=l := Fin.rev_injective slots
      subst l; exact ⟨hit.symm,heights⟩
  apply separate deep hk p q n m hn hm A B odd head parity j (fun i ne => (outside i ne).1)
  intro i ne
  simpa only [time,time',bits,bits',Fin.rev_rev] using (outside i ne).2

end Arrow
