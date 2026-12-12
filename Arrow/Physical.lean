import Quantitative.ActualCyclicMatching
import Quantitative.RendererReindex

/-! The two coordinate definitions of Quantitative.EnvelopeDegree,
used independently of the envelope counting argument. -/
namespace CoefficientTwoPrecision.PhysicalBits
open FiniteRoles RobustMatching BatchSafety ActualCyclicMatching
variable {M d : Nat} [NeZero M]

def phaseCuts (q : Fin (d + 2) → Fin M) (t : ZMod M) (phase : Fin (d + 2) → Bool) :
    Fin (d + 2) → Fin M := fun i => translationCut (cutValue (q i) + t + (bit (phase i) : ZMod M))

theorem phaseCuts_represents (q : Fin (d + 2) → Fin M) (t : ZMod M)
    (phase : Fin (d + 2) → Bool) :
    Represents (fun i => cutValue (q i)) t phase (phaseCuts q t phase) := by
  intro i
  exact translationCut_value _

end CoefficientTwoPrecision.PhysicalBits
