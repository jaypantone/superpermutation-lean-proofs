import Round4.SparseEpoch

namespace Round4.Rate

/-- Equation (9) for an ordinary covering word at every admissible precision. -/
theorem precision_word_bound : PrecisionWordBound := by
  intro n R hr index size
  obtain ⟨a,rfl⟩ := index
  obtain ⟨m,S,room,half,large,price,circles,pending⟩ := sparse_schedule a n hr size
  exact word_after_sparse S hr size room half large price circles pending

/-- For every n at the stated onset, there exists a single ordinary
superpermutation with normalized error at most 1833 n^(-2/13). -/
theorem effective_upper : EffectiveUpper := effective_of_precision precision_word_bound

end Round4.Rate
