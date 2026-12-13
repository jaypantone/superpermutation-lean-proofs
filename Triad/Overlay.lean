import Triad.Lanes

/-! Overlay the temporary streams on low address fields. Two cuts
with levels differing by at most one have a common separation point. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096

abbrev Width := ℕ → ℕ
def start (d : Width) : ℕ → ℕ
  | 0 => 0
  | j+1 => start d j+d j

def combine (d : Width) (x : Fields) (t : Stream) : Fields :=
  fun i k => if k<d i then x i k+t (start d i+k) else 0

def small (d : Width) (x : Fields) := ∀ i, short (x i) (d i)

structure SplitAt (d : Width) (j : ℕ) (x : Fields) (t : Stream) : Prop where
  fits : small d x
  zero : ∀ i, i<j → x i=0
  top : short t (start d j)

variable {d : Width} {i j k : ℕ} {x y : Fields} {t r : Stream}

theorem start_mono (d : Width) : Monotone (start d) := by
  apply monotone_nat_of_le_succ
  intro n; rw [start];omega

theorem start_location (h : k<start d j) :
    ∃ i, i<j ∧ ∃ a, a<d i ∧ k=start d i+a := by
  induction j with
  | zero => rw [start] at h;omega
  | succ j ih =>
    by_cases l : k<start d j
    · obtain ⟨i,v,r⟩ := ih l
      exact ⟨i,by omega,r⟩
    rw [start] at h
    exact ⟨j,by omega,k-start d j,by omega,by omega⟩

theorem short.sub (a : short t j) (b : short r j) : short (t-r) j :=
  fun n l => by rw [Pi.sub_apply,a _ l,b _ l,sub_self]

theorem short.extend (a : short t j) (b : j≤k) : short t k := fun n l => a n (b.trans l)

theorem SplitAt.sub (p : SplitAt d j x t) (q : SplitAt d j y r) : SplitAt d j (x-y) (t-r) := by
  refine ⟨fun i => (p.fits i).sub (q.fits i),?_,p.top.sub q.top⟩
  intro i l;rw [Pi.sub_apply,p.zero _ l,q.zero _ l,sub_self]

theorem combine_sub (d : Width) (x y : Fields) (t r : Stream) :
    combine d x t-combine d y r=combine d (x-y) (t-r) := by
  funext i k
  simp only [combine,Pi.sub_apply]
  split <;> abel

theorem SplitAt.read (a : SplitAt d j x t) (b : SplitAt d j y r)
    (e : combine d x t=combine d y r) : x=y ∧ t=r := by
  constructor
  · funext i k
    by_cases h : i<j
    · rw [a.zero i h,b.zero i h]
    by_cases l : k<d i
    · have v : start d j≤start d i+k := le_trans (start_mono d (by omega : j≤ i)) (by omega)
      simpa only [combine,ite_eq_left l,a.top _ v,b.top _ v,add_zero] using congrFun (congrFun e i) k
    rw [a.fits i _ (by omega),b.fits i _ (by omega)]
  funext k
  by_cases l : k<start d j
  · obtain ⟨i,h,m,u,rfl⟩ := start_location l
    simpa only [combine,ite_eq_left u,a.zero i h,b.zero i h,Pi.zero_apply,zero_add]
      using congrFun (congrFun e i) m
  rw [a.top _ (by omega),b.top _ (by omega)]

end
end Barrier.Lift.Wiring

