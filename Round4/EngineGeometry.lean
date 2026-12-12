import Round4.SectionOne
import Quantitative.PhysicalJointStates
import Quantitative.BatchSafety

namespace Round4.Catalogue
open Finset CoefficientTwoPrecision
open RobustMatching BatchSafety PhysicalJointStates JointStates

/-- Every raw shape in Section 1 meets the actual robust-frame hypothesis
of the pinned literal contour construction. -/
theorem raw_robust {d M r h : Nat} [NeZero M] {q : Shape (d+1) M} (raw : RawGeometry r h q) :
    Wide (fun i => cutValue (q i)) := by
  constructor
  · intro i j e lo hi eq
    by_contra ne
    apply raw.zeroSeparated j i (Ne.symm ne) e (by rw [abs_le]; omega)
    exact eq
  obtain ⟨pos,ne,safe⟩ := raw.pins
  have pin (p) : Pin (fun i => cutValue (q i)) (pos p) := by
    intro i j b diff e lo hi eq
    by_contra bad
    apply safe p i b j (fun f => f.elim bad (fun h => diff h.1)) e (by rw [abs_le]; omega)
    exact sub_eq_iff_eq_add.mpr (eq.trans (add_comm _ _))
  exact ⟨_,_,ne,pin false,pin true⟩

end Round4.Catalogue
