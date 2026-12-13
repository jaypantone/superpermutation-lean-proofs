import Triad.Heights

/-! The last minimum on the left and the first minimum on the right.
These correspond respectively to the step just before and just after the flip. -/
namespace Triad

variable {t : ℕ} {w v : Tape t} {c : Color} {i j : Fin t}

structure Left (w : Tape t) (c : Color) (i : Fin t) : Prop where
  color : w i = c
  chose : ∃ h, Longest w c h ∧ h ≤ i.val ∧
    (∀ x, h ≤ x → x ≤ t → level w c i ≤ level w c x) ∧
    (∀ x, i.val < x → x ≤ t → level w c i < level w c x)

structure Right (v : Tape t) (d : Color) (i : Fin t) : Prop where
  color : v i = d
  chose : ∃ h, Longest v d h ∧ h ≤ i.val ∧
    (∀ x, h ≤ x → x ≤ t → level v (down d) (i.val+1) ≤ level v (down d) x) ∧
    (∀ x, h ≤ x → x ≤ i.val → level v (down d) (i.val+1) < level v (down d) x)

theorem Longest.unique {g h : ℕ} (a : Longest w c g) (b : Longest w c h) : g = h :=
  le_antisymm (a.2 _ b.1) (b.2 _ a.1)

theorem Left.unique (a : Left w c i) (b : Left w c j) : i = j := by
  obtain ⟨h,eh,hi,p,q⟩ := a.chose
  obtain ⟨g,eg,gj,u,v⟩ := b.chose
  have e := eh.unique eg
  subst g
  by_cases d : i.val < j.val
  · exact False.elim ((q j d j.isLt.le).not_ge (u i hi i.isLt.le))
  by_cases f : j.val < i.val
  · exact False.elim ((v i f i.isLt.le).not_ge (p j gj j.isLt.le))
  omega

theorem Right.unique (a : Right w c i) (b : Right w c j) : i = j := by
  obtain ⟨h,eh,hi,p,q⟩ := a.chose
  obtain ⟨g,eg,gj,u,v⟩ := b.chose
  have e := eh.unique eg
  subst g
  by_cases d : i.val < j.val
  · exact False.elim ((v (i.val+1) (by omega) d).not_ge (p (j.val+1) (by omega) j.isLt))
  by_cases f : j.val < i.val
  · exact False.elim ((q (j.val+1) (by omega) f).not_ge (u (i.val+1) (by omega) i.isLt))
  omega

namespace Switch

theorem length_iff (e : Switch w v c i) (h : ℕ) (hi : h ≤ i.val) :
    Longest w c h ↔ Longest v (up c) h := by
  rw [Longest,Longest,e.hit _ hi]
  refine and_congr_right fun _ => ⟨fun f u hu => ?_,fun f u hu => ?_⟩
  · by_contra! g
    exact g.not_ge (f u ((e.hit _ (by omega)).mpr hu))
  · by_contra! g
    exact g.not_ge (f u ((e.hit _ (by omega)).mp hu))

theorem at_flip (e : Switch w v c i) :
    level v c (i.val+1) = level w c i + 1 := by
  rw [e.level_change,ite_eq_right (by omega),add_zero,level_succ w c i,e.1,bit_self,bit_up]
  omega

theorem chosen (e : Switch w v c i) : Left w c i ↔ Right v (up c) i := by
  constructor
  · intro a
    obtain ⟨h,eh,hi,p,q⟩ := a.chose
    refine ⟨e.2.1,h,(e.length_iff _ hi).mp eh,hi,?_,?_⟩
    · intro x hx xt
      rw [down_up,e.at_flip,e.level_change]
      split
      · have := p x hx xt
        omega
      next gx =>
        have := q x (by omega) xt
        omega
    · intro x hx xi
      rw [down_up,e.at_flip,e.level_change,ite_eq_left xi]
      have := p x hx (by omega)
      omega
  · intro b
    obtain ⟨h,eh,hi,p,q⟩ := b.chose
    simp only [down_up,e.at_flip] at p q
    refine ⟨e.1,h,(e.length_iff _ hi).mpr eh,hi,?_,?_⟩
    · intro x hx xt
      by_cases xi : x ≤ i.val
      · have f := q x hx xi
        rw [e.level_change,ite_eq_left xi] at f
        omega
      · have f := p x hx xt
        rw [e.level_change,ite_eq_right xi] at f
        omega
    · intro x xi xt
      have f := p x (by omega) xt
      rw [e.level_change,ite_eq_right (by omega)] at f
      omega

/-- A right endpoint using an earlier site forces the left endpoint to
have a hit, and every left choice is earlier than this alternative. -/
theorem earlier (e : Switch w v c i) (b : Right v (up c) j) (ji : j.val < i.val) :
    (∃ h, Hit w c h) ∧ ∀ k, Left w c k → k.val < i.val := by
  obtain ⟨g,eg,gj,u,_⟩ := b.chose
  have f := (e.length_iff g (by omega)).mpr eg
  refine ⟨⟨g,f.1⟩,fun k a => ?_⟩
  by_contra! alt
  rcases eq_or_lt_of_le alt with h|h
  · have eq := Fin.ext h
    subst k
    have := b.unique (e.chosen.mp a)
    omega
  obtain ⟨h',eh,_,p,_⟩ := a.chose
  have heq := eh.unique f
  subst h'
  have x := p (j.val+1) (by omega) j.isLt
  have y := u k (by omega) k.isLt.le
  rw [down_up,e.level_change,e.level_change,ite_eq_left (show j.val + 1 ≤ i.val from ji),ite_eq_right h.not_ge] at y
  omega
end Switch
end Triad
