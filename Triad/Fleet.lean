import Triad.LiftUnique
import Triad.TrackWinner

/-! A common alphabet with one local alphabet per track. The
modulus in the erasure test is allowed to vary with the track. -/
namespace Barrier.Lift

structure Fleet (α : Type) (β : ℕ → Type) where
  count : ℕ
  anchor : α → Bool
  belongs : ℕ → α → Bool
  name : (i : ℕ) → α → β i
  letter : (i : ℕ) → β i → α
  read : ∀ i x, belongs i x=true → letter i (name i x)=x
  single : ∀ i j, i≠j → apart (belongs i) (belongs j)
  cover : ∀ x, anchor x=false → ∃ i<count, belongs i x=true
  away : ∀ i x, belongs i x=true → anchor x=false

variable {α : Type} {β : ℕ → Type} {g : ℕ}
  {W Z : Gaps α g} {A : Plan α g} {x y : α} {i j m : ℕ} {a : Fin g}

namespace Fleet
variable (F : Fleet α β)

def data (W : Gaps α g) : Tracks.Data β (Fin g) :=
  fun i k => (project (F.belongs i) W k).map (F.name i)

theorem size (W : Gaps α g) (i : ℕ) :
    Gap.population (F.data W i)=Gap.population (project (F.belongs i) W) := by
  funext k
  simp [Gap.population,data]

theorem readback (W : Gaps α g) (i : ℕ) (k : Fin g) :
    (F.data W i k).map (F.letter i)=project (F.belongs i) W k := by
  rw [data,List.map_map]
  exact (List.map_congr_left (g:=id) (fun x h => F.read _ _ (List.mem_filter.mp h).2)).trans
    (List.map_id _)

theorem read_eq (e : F.data W i=F.data Z i) :
    project (F.belongs i) W=project (F.belongs i) Z := by
  funext k
  rw [← F.readback W i k,← F.readback Z i k,e]

theorem name_eq (p : F.belongs i x=true) (q : F.belongs i y=true)
    (e : F.name i x=F.name i y) : x=y :=
  (F.read _ _ p).symm.trans ((congrArg _ e).trans (F.read _ _ q))

theorem others (h : ∀ J, apart (F.belongs i) J → project J Z=project J W)
    (j : ℕ) (ne : j≠i) : F.data Z j=F.data W j := by
  funext k
  rw [data,data,h _ (F.single _ _ ne.symm)]

theorem insert (z : Insertion (project (F.belongs i) W) x (project (F.belongs i) Z) a m) :
    Insertion (F.data W i) (F.name i x) (F.data Z i) a m := by
  obtain ⟨s,t,u,v,h⟩ := z.atSite
  exact ⟨⟨s.map (F.name i),t.map (F.name i),by simp [data,u],by simp [data,v],by simp [h]⟩,
    fun j ne => by simp only [data,z.off _ ne]⟩

theorem unique (h : (word A W).Nodup) (i : ℕ) (j k : Fin g) (x : β i)
    (p : x∈F.data W i j) (q : x∈F.data W i k) : j=k := by
  have v (a : Fin g) (e : x∈F.data W i a) : F.letter i x ∈ band A W a := by
    have w := List.mem_map_of_mem (f:=F.letter i) e
    rw [F.readback] at w
    exact List.mem_cons_of_mem _ (List.mem_filter.mp w).1
  exact Gap.gap_unique h (order_all _) (order_all _) (v _ p) (v _ q)

theorem seen {T : Trip α g} {r : Passage.Row α} (l : Trip.Seen (F.belongs i) T r Z) :
    (∀ j, j≠i → F.data Z j=F.data T.W j) ∧
    ∃ a m, Insertion (F.data T.W i) (F.name i T.x) (F.data Z i) a m ∧
      Circle.Visits T.i.val T.j.val ⟨a.val,m⟩ := by
  obtain ⟨k,n,w,v,_⟩ := l.own
  exact ⟨F.others l.others,_,_,F.insert w,v⟩

end Fleet
end Barrier.Lift

