import Triad.TrackWinner

/-! A uniform residue has a hit for each singleton, and that
deletion is uniquely determined even before the eight bits. -/
namespace Barrier.Gap
noncomputable section
open Finset
open scoped Classical
variable {α ι : Type*} [Fintype ι]
variable {W : Projection α ι} {i j : ι} {x y : α} {V : Projection α ι}

def emptyAt (W : Projection α ι) (i : ι) : Projection α ι := fun j => if j=i then [] else W j

def isolated (W : Projection α ι) := univ.filter fun i => (W i).length=1

def prizes (W : Projection α ι) (L : Labels α) (D : ι → α → Hue) :=
  (isolated W).image (fun i => L.check D (emptyAt W i))

omit [Fintype ι] in
theorem single_delete (s : W i=[x]) : Labels.Deletes W i x (emptyAt W i) :=
  ⟨⟨[],[],s,by simp [emptyAt]⟩, fun j ne => by simp [emptyAt,ne]⟩

omit [Fintype ι] in
theorem single_unique (s : W i=[x]) (a : Labels.Deletes W i y V) :
    x=y ∧ V=emptyAt W i := by
  obtain ⟨p,q,e,f⟩ := a.site
  have h := congrArg List.length (s.symm.trans e)
  simp only [List.length_cons,List.length_nil,List.length_append] at h
  have ep : p=[] := List.length_eq_zero_iff.mp (by omega)
  have eq : q=[] := List.length_eq_zero_iff.mp (by omega)
  subst p
  subst q
  refine ⟨(List.cons.inj (s.symm.trans e)).1,?_⟩
  funext j
  by_cases w : j=i
  · subst j
    simp [emptyAt,f]
  simp [emptyAt,w,a.off j w]

variable (L : Labels α) (D : ι → α → Hue)

theorem hit_unique (dist : ∀ i j z, z∈W i → z∈W j → i=j)
    (s : W i=[x]) (a : Labels.Deletes W j y V)
    (h : L.check D (emptyAt W i)=L.check D V) :
    i=j ∧ x=y ∧ V=emptyAt W i := by
  have e := Labels.gap (single_delete s) a dist h
  subst j
  exact ⟨rfl,single_unique s a⟩

theorem hit_count (dist : ∀ i j z, z∈W i → z∈W j → i=j) :
    (prizes W L D).card=(isolated W).card := by
  apply Finset.card_image_iff.mpr
  intro i a j b h
  obtain ⟨x,s⟩ := List.length_eq_one_iff.mp (mem_filter.mp a).2
  obtain ⟨y,t⟩ := List.length_eq_one_iff.mp (mem_filter.mp b).2
  exact Labels.gap (single_delete s) (single_delete t) dist h

theorem recover_hit (dist : ∀ i j z, z∈W i → z∈W j → i=j)
    {r : ℤ} (h : r ∈ prizes W L D) :
    ∃ i x, W i=[x] ∧ L.check D (emptyAt W i)=r ∧
        ∀ j y V, Labels.Deletes W j y V → L.check D V=r →
          i=j ∧ x=y ∧ V=emptyAt W i := by
  obtain ⟨i,a,e⟩ := mem_image.mp h
  obtain ⟨x,s⟩ := List.length_eq_one_iff.mp (mem_filter.mp a).2
  exact ⟨i,x,s,e,fun _ _ _ b z => hit_unique L D dist s b (e.trans z.symm)⟩

theorem sixth (dist : ∀ i j z, z∈W i → z∈W j → i=j)
    (pos : 1 ≤ L.size) (large : L.size ≤ 2*((isolated W).card:ℤ)) :
    L.modulus ≤ 6*((prizes W L D).card:ℤ) := by
  rw [hit_count L D dist]
  unfold Labels.modulus
  omega
end
end Barrier.Gap

