import Round4.ConflictGraph
import Round4.CellDraws

namespace Round4.Catalogue
open Finset
variable {nOrd M L g p : Nat} [NeZero M]

def cellTag (L : Nat) (q : Shape nOrd M) : Fin (nOrd+1) → Fin M :=
  fun i => ⟨cell L q i,lt_of_le_of_lt (Nat.div_le_self ..) (q i).isLt⟩

omit [NeZero M] in
theorem cellTag_eq {q v : Shape nOrd M} : cellTag L q = cellTag L v ↔ cell L q = cell L v := by
  constructor
  · intro h; exact funext (fun i => congrArg Fin.val (congrFun h i))
  · intro h; exact funext (fun i => Fin.ext (congrFun h i))

abbrev Prescription (p : Nat) := Fin 2 × Fin 3 × Fin 3 × Fin p × Fin p

/-- The two endpoint moduli, the penultimate modulus and the first two
position-weighted moments in section 1, evaluated on the bare cuts. -/
def prescription [NeZero p] (hd : 0 < nOrd) (q : Shape nOrd M) : Prescription p :=
  (Fin.ofNat 2 (q ⟨1,by omega⟩).val, Fin.ofNat 3 (q ⟨nOrd-1,by omega⟩).val,
   Fin.ofNat 3 (q ⟨nOrd,by omega⟩).val,
   Fin.ofNat p (∑ i : Fin (nOrd+1), i.val * (q i).val),
   Fin.ofNat p (∑ i : Fin (nOrd+1), i.val^2 * (q i).val))

noncomputable def drawCode (h : p < 2*(nOrd+2)) : Prescription p ↪ Fin (72*(nOrd+2)^2) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    simp only [Prescription,Fintype.card_prod,Fintype.card_fin]
    have hp := Nat.pow_le_pow_left h.le 2
    nlinarith only [hp]))

/-- One finite product space for the actual bins and all five residues.
Every draw removes every cross-cell collision. The statement also records
the exact initial marginal as an upper bound on each surviving marginal. -/
theorem draw_shape_catalogues [NeZero p] (raw : Finset (Shape nOrd M)) (hd : 0 < nOrd)
    (hp : p < 2*(nOrd+2)) (geom : ∀ q ∈ raw, GapShape g q)
    (bins : ∀ q ∈ raw, Binned L q) (clean : ∀ q ∈ raw, ¬Exceptional (g+1) q)
    (hg : 0 < g) (hL : 0 < L) (odd : Odd nOrd) (pad : Nat.ModEq ((nOrd+2)*nOrd) M (nOrd+2)) :
    let Ω := (Fin (nOrd+1) → Fin M) → Fin (72*(nOrd+2)^2)
    ∃ cats : Ω → Finset (Shape nOrd M),
      (∀ w, cats w ⊆ raw) ∧
      (∀ w, ∀ q ∈ cats w, ∀ v ∈ cats w, cell L q = cell L v →
        prescription (p := p) hd q = prescription hd v) ∧
      (∀ w, ∀ q ∈ cats w, ∀ v ∈ cats w, PositionalConflict q v → cell L q = cell L v) ∧
      (∀ q, 72*(nOrd+2)^2 * (univ.filter (fun w => q ∈ cats w)).card ≤ Fintype.card Ω) ∧
      raw.card * Fintype.card Ω ≤ 87*(nOrd+2)^2 * ∑ w, (cats w).card := by
  classical
  obtain ⟨degree,orient⟩ := cross_graph geom bins clean hg hL odd pad
  let tag := cellTag (M := M) (nOrd := nOrd) L
  let code := fun (q : Shape nOrd M) => drawCode hp (prescription hd q)
  obtain ⟨cats,each,avg,_⟩ := sample_and_prune raw (nOrd+2) (by omega) tag code (crossEdges L raw)
    (fun q _ => (degree q).le) (fun q _ v hv eq => (mem_filter.mp hv).2 (cellTag_eq.mp eq.symm))
  refine ⟨cats,fun w => (each w).1,?_,?_,?_,avg⟩
  · intro w q hq v hv hcell
    apply (drawCode hp).injective
    exact ((each w).2.1 q hq).symm.trans ((congrArg w (cellTag_eq.mpr hcell)).trans ((each w).2.1 v hv))
  · intro w q hq v hv conf
    by_contra ne
    rcases orient q ((each w).1 hq) v ((each w).1 hv) ne conf with o|o
    · exact (each w).2.2 q hq v o hv
    · exact (each w).2.2 v hv q o hq
  · intro q
    have sub : (univ.filter (fun w => q ∈ cats w)) ⊆ selectedDraws (tag q) (code q) := by
      intro w hw
      exact mem_filter.mpr ⟨mem_univ _,(each w).2.1 q (mem_filter.mp hw).2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (selection_mass (tag q) (code q)).le

end Round4.Catalogue
