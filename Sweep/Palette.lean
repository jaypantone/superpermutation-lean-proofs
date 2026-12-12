import Sweep.Draw
import Round4.PhysicalCatalogue

/-! The resulting palette includes one coarse address, the fifteen landmark
moduli, and the grid check. Its random masks contribute a factor of 16. -/
namespace Sweep
open Round4.Catalogue Finset
variable {M n g L b d H : ℕ} [NeZero M]

def bins (n g M : ℕ) := 4*n*g/M + 1
def colors (n g M b d : ℕ) := bins n g M * 7^15 * (Grid.period b d)^2 * (2*b)^d

theorem coloring (hd : 2 ≤ n) (hb : 0<b) (enough : colors n g M b d ≤ H) :
    ∃ color : Shape n M → Fin H, ∀ q v, GapShape g q → GapShape g v →
      color q = color v → coarse hd q = coarse hd v ∧ check b d q = check b d v := by
  classical
  let C := Fin (bins n g M) × Check b d
  have : NeZero (Grid.period b d) := ⟨by unfold Grid.period; positivity⟩
  have : NeZero (2*b) := ⟨by positivity⟩
  have : NeZero (bins n g M) := ⟨Nat.succ_ne_zero _⟩
  have bound : Fintype.card C ≤ H := by
    refine le_trans (le_of_eq ?_) enough
    simp only [C,Check,Marks,Grid.Code,Grid.Image,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fun,ZMod.card,colors]
    ring
  let e : C ↪ Fin H := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb bound)
  let index (q : Shape n M) := Fin.ofNat (bins n g M) (coarse hd q)
  have good (q : Shape n M) (hq : GapShape g q) : (index q).val = coarse hd q := by
    let j : Fin n := ⟨0,by omega⟩
    have u := hq.ordinary j
    rw [show j.castSucc = 0 from rfl,show j.succ = fstI hd from rfl,hq.anchor,Fin.val_zero] at u
    have lt : coarse hd q < bins n g M :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left (4*n) (by omega)))
    exact Nat.mod_eq_of_lt lt
  refine ⟨fun q => e (index q,check b d q),?_⟩
  intro q v hq hv h
  obtain ⟨u,s⟩ := Prod.mk.inj (e.injective h)
  exact ⟨(good q hq).symm.trans ((congrArg Fin.val u).trans (good v hv)),s⟩

theorem uniform_draw {V W : Type} [Fintype W] [DecidableEq V] [DecidableEq W]
    (raw : Finset V) (votes : V → Finset W) {B : ℕ}
    (mass : ∀ q ∈ raw, B*(votes q).card = Fintype.card W) :
    ∃ cats : W → Finset V,
      (∀ w q, q ∈ cats w ↔ q ∈ raw ∧ w ∈ votes q) ∧
      (∀ q, B*(univ.filter (fun w => q ∈ cats w)).card ≤ Fintype.card W) ∧
      raw.card*Fintype.card W = B*∑ w, (cats w).card := by
  let cats (w : W) := raw.filter (fun q => w ∈ votes q)
  refine ⟨cats,fun _ _ => mem_filter,?_,?_⟩
  · intro q
    by_cases h : q ∈ raw
    · have e : univ.filter (fun w => q ∈ cats w) = votes q := by ext; simp [cats,h]
      rw [e,mass q h]
    · simp [cats,h]
  · have twoways : ∑ w, (cats w).card = ∑ q ∈ raw, (votes q).card := by
      simp only [cats,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← card_filter]
      simp
    rw [twoways,mul_sum]
    simp only [← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun q h => (mass q h).symm)

theorem physical (trip : n=3*(n/3)) (big : 4≤n/3) (raw : Finset (Shape n M)) (valid : ∀ q ∈ raw, CodingShape g L q)
    (hd : 2 ≤ n) (hg : 0 < g) (hL : 0 < L) (size : (n+1)*L+n < M)
    (room : 16*n < M) (space : 2*L+4 ≤ M)
    (hb : 0<b) (hk : n+1 < b^d) (enough : colors n g M b d ≤ H) :
    let Ω := Ticket M H × ZMod (n+2)
    ∃ cats : Ω → Finset (Shape n M),
      (∀ w, cats w ⊆ raw) ∧
      (∀ w, ∀ q ∈ cats w, Radius.tint (n+2) q = w.2) ∧
      (∀ w, ∀ q ∈ cats w, ∀ v ∈ cats w, q ≠ v → ∀ dir dir' l l' a b,
        ((sweepSites q dir l a) ∩ (sweepSites v dir' l' b)).card < n) ∧
      raw.card*Fintype.card Ω = (16*H*(n+2))*∑ w, (cats w).card := by
  obtain ⟨color,dec⟩ := coloring hd hb enough
  let vote (q : Shape n M) := ballots hd L color q ×ˢ ({Radius.tint (n+2) q} : Finset (ZMod (n+2)))
  have mass (q) (hq : q∈raw) : 16*H*(n+2)*(vote q).card = Fintype.card (Ticket M H × ZMod (n+2)) := by
    rw [Fintype.card_prod,ZMod.card,← ballots_card hd hL color (valid q hq)]
    simp only [vote,card_product,card_singleton,mul_one]; ring
  obtain ⟨cats,definition,_,avg⟩ := uniform_draw raw vote mass
  refine ⟨cats,fun w q hq => ((definition w q).mp hq).1,?_,?_,avg⟩
  · intro w q hq
    exact (mem_singleton.mp (mem_product.mp ((definition w q).mp hq).2).2).symm
  intro w q hq v hv ne dir dir' l l' a b'
  obtain ⟨mq,wq⟩ := (definition w q).mp hq
  obtain ⟨mv,wv⟩ := (definition w v).mp hv
  have cq := valid q mq
  have cv := valid v mv
  obtain ⟨p,y,eq⟩ := sweep_represented q dir l a
  obtain ⟨t,z,eq'⟩ := sweep_represented v dir' l' b'
  rw [eq,eq']
  by_contra! overlap
  have tint := (mem_singleton.mp (mem_product.mp wq).2).symm.trans (mem_singleton.mp (mem_product.mp wv).2)
  exact ne (winner_unique trip big hg hL room hb hk size space cq cv (mem_product.mp wq).1 (mem_product.mp wv).1
    (dec q v cq.gaps cv.gaps) tint (conflict_of_overlap cq.gaps cv.gaps hg p t y z overlap))
end Sweep
