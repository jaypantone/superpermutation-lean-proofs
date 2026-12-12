import AlmanacDefs
import Sweep.Almanac

namespace AlmanacSubmission

/-- For all n ≥ 2^50466870, the shortest length S(n) satisfies
|S(n) − (n! + (n−1)! + (n−2)! + 2(n−4)!)| ≤ (n−4)! n^(−1/3) exp(sqrt(192 log 2 log n)). -/
theorem explicit_third_with_remainder : Sweep.AlmanacErrorBound :=
  Sweep.almanac_error_bound

end AlmanacSubmission


