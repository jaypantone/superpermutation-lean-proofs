import Round4.DiagonalMatching

namespace Round4.Catalogue
open Finset
variable {nOrd M : Nat} [NeZero M]

/-- Only the following parts of the raw shape conditions in section 1
enter the coding proof. Further population tests can restrict raw freely. -/
structure CodingShape (g L : Nat) (q : Shape nOrd M) : Prop where
  gaps : GapShape g q
  bins : Binned L q
  clean : ¬Exceptional (g+1) q
  differences : Separated L q

end Round4.Catalogue
