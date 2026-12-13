import Triad.TagLaw

/-! A three-way finite mixture with strictly positive stop rate. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}

structure Rates where
  x : ℝ
  y : ℝ
  z : ℝ
  stop : 0<x
  inside : 0≤y
  outside : 0≤z
  total : x+y+z=1

namespace Rates
variable (r : Rates)
theorem less : r.z<1 := by linarith [r.stop,r.inside,r.total]

def mix (a b c : Lottery α) : Lottery α where
  avg f := r.x*a.avg f+r.y*b.avg f+r.z*c.avg f
  const u := by rw [a.const,b.const,c.const,←add_mul,←add_mul,r.total,one_mul]
  mono h := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (a.mono h) r.stop.le)
      (mul_le_mul_of_nonneg_left (b.mono h) r.inside))
    (mul_le_mul_of_nonneg_left (c.mono h) r.outside)
  add f h := by rw [a.add,b.add,c.add];ring
  mul t f := by rw [a.mul,b.mul,c.mul];ring
  choice f := by
    let t := r.x*a.avg f+r.y*b.avg f+r.z*c.avg f
    by_contra! v
    obtain ⟨u,A⟩ := a.choice f
    obtain ⟨w,B⟩ := b.choice f
    obtain ⟨l,C⟩ := c.choice f
    have h : r.x*t+r.y*t+r.z*t<t := add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_lt_of_le (v u) A) r.stop)
        (mul_le_mul_of_nonneg_left ((v w).le.trans B) r.inside))
      (mul_le_mul_of_nonneg_left ((v l).le.trans C) r.outside)
    rw [←add_mul,←add_mul,r.total,one_mul] at h
    exact (lt_irrefl _ h)

theorem finite {a b c : Lottery α} (A : Finite a) (B : Finite b) (C : Finite c) :
    Finite (r.mix a b c) := by
  intro β q f
  change r.x*a.avg (fun x => q.avg (f x))+r.y*b.avg (fun x => q.avg (f x))+
    r.z*c.avg (fun x => q.avg (f x))=q.avg (fun y => r.x*a.avg (fun x => f x y)+
    r.y*b.avg (fun x => f x y)+r.z*c.avg (fun x => f x y))
  rw [A q f,B q f,C q f,q.add,q.add,q.mul,q.mul,q.mul]

end Rates
end
end Barrier.Sampling

