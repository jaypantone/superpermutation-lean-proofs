import Sweep.Shift
import Sweep.Cell
import Round4.CellDraws

namespace Sweep
open Round4.Catalogue Finset
variable {M n g L b d H : ℕ} [NeZero M] {q v : Shape n M} {a z : ZMod M}
  {S : Finset (ZMod M)} {δ ε : Fin (n+1) → Bool}

abbrev Mask (M : ℕ) := Fin M → Fin 2
abbrev Ticket (M H : ℕ) := Mask M × Mask M × Fin H

def pass (hd : 2 ≤ n) (L : ℕ) (q : Shape n M) (i : Fin (n+1)) : Finset (Mask M) :=
  (selectedDraws (tag L (q i)) 1) ∩ (selectedDraws (tag L (gap hd q)) 0)

def ballots (hd : 2 ≤ n) (L : ℕ) (color : Shape n M → Fin H) (q : Shape n M) :
    Finset (Ticket M H) := pass hd L q (fstI hd) ×ˢ (pass hd L q (sndI hd) ×ˢ {color q})

theorem ballots_card (hd : 2 ≤ n) (hL : 0<L) (color : Shape n M → Fin H)
    (valid : CodingShape g L q) :
    (16*H)*(ballots hd L color q).card = Fintype.card (Ticket M H) := by
  have a : 4*(pass hd L q (fstI hd)).card = Fintype.card (Mask M) := joint_selection_mass (B := 2)
    (separated_gap hd valid.gaps valid.differences hL _ (indexBounds hd).1.ne' (.inl rfl)) 1 0
  have b' : 4*(pass hd L q (sndI hd)).card = Fintype.card (Mask M) := joint_selection_mass (B := 2)
    (separated_gap hd valid.gaps valid.differences hL _ ((indexBounds hd).1.trans (indexBounds hd).2).ne' (.inr rfl)) 1 0
  simp only [ballots,card_product,card_singleton,Ticket,Fintype.card_prod,Fintype.card_fin]
  calc
    _ = (4*(pass hd L q (fstI hd)).card) * ((4*(pass hd L q (sndI hd)).card)*H) := by ring
    _ = _ := by rw [a,b']

omit [NeZero M] in
theorem chosen {hd : 2 ≤ n} {color : Shape n M → Fin H} {w : Ticket M H}
    (win : w ∈ ballots hd L color q) :
    w.1 (tag L (q (fstI hd))) = 1 ∧ w.1 (tag L (gap hd q)) = 0 ∧
    w.2.1 (tag L (q (sndI hd))) = 1 ∧ w.2.1 (tag L (gap hd q)) = 0 ∧
    w.2.2 = color q := by
  simpa only [ballots,pass,mem_product,mem_singleton,mem_inter,selectedDraws,mem_filter,mem_univ,
    true_and,and_assoc] using win

theorem omitted_unique {hd : 2 ≤ n} {color : Shape n M → Fin H} {w : Ticket M H}
    (hg : 0 < g) (hL : 0 < L) (room : 16*n < M)
    (cq : CodingShape g L q) (cv : CodingShape g L v)
    (wq : w ∈ ballots hd L color q) (wv : w ∈ ballots hd L color v)
    (same : coarse hd q = coarse hd v)
    {raw : Finset (Shape n M)} (edge : v ∈ markedNeighbours raw q) : Close L q v := by
  obtain ⟨_,p,t,a,z,fz,fb⟩ := mem_markedNeighbours.mp edge
  have fa : fullSites q p.mask 0 = insert 0 (observation q p) := by
    have m : site q p.mask 0 0 ∈ fullSites q p.mask 0 := mem_image.mpr ⟨0,mem_univ _,rfl⟩
    rw [site_mark cq.gaps] at m
    exact (insert_erase m).symm
  have fx : 0 ∉ observation q p := by simp [observation]
  by_cases kept : a ∈ observation q p
  · obtain ⟨_,e1,_,e2,_⟩ := chosen wq
    obtain ⟨v1,_,v2,_,_⟩ := chosen wv
    rcases gap_collision hd cq.gaps cv.gaps hg cv.bins fa fx fb kept with h|h
    · rw [h,v1] at e1; contradiction
    · rw [h,v2] at e2; contradiction
  · have m : site v t.mask a 0 ∈ fullSites v t.mask a := mem_image.mpr ⟨0,mem_univ _,rfl⟩
    rw [site_mark cv.gaps,fb] at m
    obtain rfl := (mem_insert.mp m).resolve_right kept
    exact close_of_bins hL <| two_omitted hd cq.gaps cv.gaps hg hL room cq.bins cv.bins fa fx fb fz same

theorem winner_unique (trip : n=3*(n/3)) (big : 4≤n/3) {hd : 2 ≤ n} {color : Shape n M → Fin H} {w : Ticket M H}
    (hg : 0 < g) (hL : 0 < L) (room : 16*n < M) (hb : 0<b) (hk : n+1 < b^d)
    (size : (n+1)*L+n < M) (space : 2*L+4 ≤ M)
    (cq : CodingShape g L q) (cv : CodingShape g L v)
    (wq : w ∈ ballots hd L color q) (wv : w ∈ ballots hd L color v)
    (decode : color q = color v → coarse hd q = coarse hd v ∧ check b d q = check b d v)
    (tint : Radius.tint (n+2) q=Radius.tint (n+2) v) (conf : PositionalConflict q v) : q = v := by
  obtain ⟨same,checks⟩ := decode ((chosen wq).2.2.2.2.symm.trans (chosen wv).2.2.2.2)
  refine within_cell_unique cq cv hg hL hd trip big hb hk size space ?_ conf checks.symm tint
  by_contra cross
  rcases conflict_has_orientation cq.gaps cv.gaps hg hL cq.bins cv.bins cq.clean cross
      univ (mem_univ _) (mem_univ _) conf with h|h
  · exact cross (omitted_unique hg hL room cq cv wq wv same h)
  · exact cross (omitted_unique hg hL room cv cq wv wq same.symm h).symm

end Sweep
