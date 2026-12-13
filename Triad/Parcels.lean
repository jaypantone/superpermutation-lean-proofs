import Triad.Bands

/-! Group the subblocks by height for their global size estimate. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}
variable {m : Width} {l : Site s t} {r : Patch Display s t} {cost : ℕ → ℕ}

def atBox (K : Arity) (c : Config) (d b m : Width) (s t : ℕ) (z : Box) :=
  ((sections K c d b z) ×ˢ (bandSites m s t z)).image (fun x => (z,x))

def atHeight (K : Arity) (c : Config) (d b m : Width) (s t h : ℕ) :=
  (layer K c.H b h).biUnion (atBox K c d b m s t)

def parcels (K : Arity) (c : Config) (d b m : Width) (s t : ℕ) :=
  (Icc 1 c.H).biUnion (atHeight K c d b m s t)

theorem atBox_iff : r∈atBox K c d b m s t z ↔
    r.1=z ∧ r.2.1∈sections K c d b z ∧ band m z r.2.2.1.level.val := by
  rw [atBox,mem_image]
  constructor
  · rintro ⟨q,v,rfl⟩
    exact ⟨rfl,(mem_product.mp v).1,in_band.mp (mem_product.mp v).2⟩
  rintro ⟨rfl,v,h⟩
  exact ⟨r.2,mem_product.mpr ⟨v,in_band.mpr h⟩,rfl⟩

theorem atHeight_iff : r∈atHeight K c d b m s t h ↔
    r.1∈layer K c.H b h ∧ r.2.1∈sections K c d b r.1 ∧ band m r.1 r.2.2.1.level.val := by
  rw [atHeight,mem_biUnion]
  constructor
  · rintro ⟨z,u,e⟩
    obtain ⟨rfl,y,t⟩ := atBox_iff.mp e
    exact ⟨u,y,t⟩
  rintro ⟨e,u,p⟩
  exact ⟨_,e,atBox_iff.mpr ⟨rfl,u,p⟩⟩

theorem atHeight_height (e : r∈atHeight K c d b m s t h) : r.1.height=h :=
  (local_iff.mp (layer_iff.mp (atHeight_iff.mp e).1).2).1

theorem parcel_iff : r∈parcels K c d b m s t ↔
    (r.1∈boxes K c.H b ∧ r.2.1∈sections K c d b r.1) ∧ band m r.1 r.2.2.1.level.val := by
  rw [parcels,mem_biUnion]
  constructor
  · rintro ⟨i,f,h⟩
    obtain ⟨p,x,y⟩ := atHeight_iff.mp h
    exact ⟨⟨mem_biUnion.mpr ⟨_,f,p⟩,x⟩,y⟩
  rintro ⟨⟨h,r⟩,q⟩
  obtain ⟨i,e,u⟩ := mem_biUnion.mp h
  exact ⟨i,e,atHeight_iff.mpr ⟨u,r,q⟩⟩

theorem by_height (K : Arity) (c : Config) (d b m : Width) (s t : ℕ) (cost : ℕ → ℕ) :
    ∑ r∈parcels K c d b m s t, cost r.1.height =
      ∑ i∈Icc 1 c.H, (atHeight K c d b m s t i).card*cost i := by
  rw [parcels,sum_biUnion]
  · refine sum_congr rfl fun i a => ?_
    rw [sum_congr rfl (show ∀ r∈atHeight K c d b m s t i, cost r.1.height=cost i from
      fun _ h => congrArg cost (atHeight_height h)),sum_const,smul_eq_mul]
  intro i _ j _ e
  exact disjoint_left.mpr (fun _ u v => e ((atHeight_height u).symm.trans (atHeight_height v)))

end
end Barrier.Lift.Layout

