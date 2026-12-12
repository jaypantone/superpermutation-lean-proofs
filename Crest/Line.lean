import Round4.MeetingWindows
import Round4.PhysicalDecoding

/-! Keep the foreign line fixed until its independent tint has been drawn.
There are only d+2 possible choices of the marked private guard. -/
namespace Crest
open Finset Real Round4.Catalogue Round4.RendererRanks Round4.GuardSampling Round4.AffineBlocks
variable {α K : Type} [DecidableEq α] [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K} {a : Line K}
attribute [local instance 10] Classical.propDecidable

def LineHit (b : Neighbour x a) (embed : Point (d+3) K ↪ α)
    (r h : Nat) (w : Guards x a ↪ Sites M) : Prop :=
  ∃ (F G : Frame α d M) (roles : Option (Fin (d+2)) ≃ Fin (d+3)),
    RawGeometry r h F.shape ∧ RawGeometry r h G.shape ∧ BalancedShape r F.shape ∧
    BalancedShape r G.shape ∧ F.bg 0=G.bg 0 ∧ F.literal.IsRotated G.literal ∧
    (∀ p, F.bg (site w p)=embed p.val) ∧
    (∀ j, G.label j=embed (point x b.val (roles j))) ∧ roles none=sharedIndex b

def Conflict (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M)
    (r h : Nat) (w : Guards x a ↪ Sites M)
    (cat : Neighbour x a → Finset (Shape (d+1) M)) : Prop :=
  ∃ (b : Neighbour x a) (F G : Frame α d M) (roles : Option (Fin (d+2)) ≃ Fin (d+3)),
    RawGeometry r h F.shape ∧ RawGeometry r h G.shape ∧ BalancedShape r F.shape ∧
    BalancedShape r G.shape ∧ F.bg 0=G.bg 0 ∧ F.literal.IsRotated G.literal ∧
    (∀ p, F.bg (site w p)=embed p.val) ∧
    (∀ j, G.label j=embed (point x b.val (roles j))) ∧ roles none=sharedIndex b ∧
    F.shape=q ∧ SweepMask G.phase ∧ G.shape∈cat b ∧ ∃ j, F.label j=G.label none

private theorem coordinates (b : Neighbour x a) (c : Fin (d+2)) :
    let S := Guards x a
    let O := Fin (Fintype.card S-(d+1))
    ∃ (e : O ⊕ Fin (d+1) ≃ S) (mark : O),
      e (.inl mark)=privateGuards b c ∧
      ∀ j, e (.inr j)=privateGuards b (c.succAbove j) := by
  let ordinary : Fin (d+1) ↪ Guards x a :=
    ⟨fun j => privateGuards b (c.succAbove j),
      (privateGuards b).injective.comp c.succAbove_right_injective⟩
  exact split_names ordinary (privateGuards b c) (by
    rintro ⟨i,eq⟩; exact c.succAbove_ne i ((privateGuards b).injective eq))

noncomputable def screen {C O Ω : Type} [Fintype O] [Fintype Ω] [DecidableEq Ω] (α : Type) [DecidableEq α]
    (r h : Nat) (choices : Finset C) (order : C → Ω ≃ GuardDraw O d M) (mark : C → O) : Finset Ω :=
  {w ∈ (univ : Finset Ω) | ∃ c∈choices, LiteralHit α r h (order c w) (mark c)}

theorem enter {C O Ω : Type} [Fintype O] [Fintype Ω] [DecidableEq Ω] (α : Type) [DecidableEq α]
    (r h : Nat) (choices : Finset C) (order : C → Ω ≃ GuardDraw O d M) (mark : C → O)
    (w : Ω) (c : C) (hc : c∈choices) (hit : LiteralHit α r h (order c w) (mark c)) :
    w∈screen α r h choices order mark :=
  mem_filter.mpr ⟨mem_univ _,c,hc,hit⟩

set_option maxHeartbeats 1000000 in
theorem line_budget {J m : Nat} (s : SampleScale r M d h J)
    (b : Neighbour x a) (embed : Point (d+3) K ↪ α)
    (many : d+1 ≤ Fintype.card (Guards x a)) (stage : M=m+Fintype.card (Guards x a)) (mp : 0<m)
    (overhead : (r:ℝ)*(4*r+Fintype.card (Guards x a)+2)/M≤0.009) :
    let Ω := Guards x a ↪ Sites M
    let hits := (univ : Finset Ω).filter (LineHit b embed r h)
    (m:ℝ)*hits.card ≤ 80*(r:ℝ)*√(r:ℝ)*Fintype.card Ω := by
  classical
  let S := Guards x a
  let O := Fin (Fintype.card S-(d+1))
  let Ω := S ↪ Sites M
  let choices := (univ : Finset (Fin (d+2)))
  choose e mark mark_name ordinary_name using coordinates b
  let order (c : Fin (d+2)) : Ω ≃ GuardDraw O d M :=
    Equiv.embeddingCongr (e c).symm (Equiv.refl _)
  let bad := (univ : Finset Ω).filter (LineHit b embed r h)
  let big := screen α r h choices order mark
  have inc : bad ⊆ big := by
    intro w hw
    have event : LineHit b embed r h w := (mem_filter.mp (show w ∈ (univ : Finset Ω).filter (LineHit b embed r h) from hw)).2
    obtain ⟨F,G,roles,rf,rg,bf,bg,anc,col,atGuard,labels,eq⟩ := event
    obtain ⟨c,perm,hv,hp⟩ := roles_without_mobile_mark roles
    rw [eq] at hv hp
    apply enter α r h choices order mark w c (mem_univ _)
    refine ⟨F,G,perm,rf,rg,bf,bg,anc,col,?_,?_⟩
    · change F.bg (site w (e c (.inl (mark c)))) = G.label (some 0)
      rw [mark_name,atGuard,labels]; exact congrArg embed (congrArg (point x b.val) hv)
    · intro j; change F.bg (site w (e c (.inr (perm j)))) = G.label (some j.succ)
      rw [ordinary_name,atGuard,labels]; exact congrArg embed (congrArg (point x b.val) (hp j))
  have count : choices.card ≤ 1^2*r := by
    simp only [choices,card_univ,Fintype.card_fin,one_pow,one_mul]
    have := s.labels; omega
  have total : Fintype.card S=Fintype.card O+d+1 := by
    have fit : d+1≤Fintype.card S := many
    simp only [O,Fintype.card_fin]; omega
  have limit := literal_collision_budget (α := α) s total stage mp overhead 1 choices count order mark
  have pay : (m:ℝ)*bad.card ≤ 80*((1:Nat):ℝ)^2*(r:ℝ)*√(r:ℝ)*Fintype.card Ω :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inc)) (by positivity)).trans limit
  rw [Nat.cast_one,one_pow,mul_one] at pay
  exact pay

end Crest
