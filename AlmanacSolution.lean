import AlmanacDefs
import Triad.Almanac

namespace AlmanacSubmission

/-- For every n ≥ 5, the least length S(n) is at most
n! + (n−1)! + (n−2)! + 2(n−4)! + 3^(3^10000000000000030) (n−5)!. -/
theorem inverse_linear_upper : Barrier.FifthBound :=
  Barrier.almanac_result

end AlmanacSubmission

