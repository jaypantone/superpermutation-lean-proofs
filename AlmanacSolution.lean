import AlmanacDefs
import Round4.Almanac

namespace AlmanacSubmission

/-- For every n ≥ 141089932134383763795094681710210024888237833, the shortest
superpermutation length S(n) satisfies
|S(n) − (n! + (n−1)! + (n−2)! + 2(n−4)!)| ≤ 1833 (n−4)! n^(−2/13). -/
theorem explicit_error_two_thirteenths : Round4.Rate.AlmanacErrorBound :=
  Round4.Rate.almanac_error_bound

end AlmanacSubmission
