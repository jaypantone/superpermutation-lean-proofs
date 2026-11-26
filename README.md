# An explicit error bound for the shortest superpermutation length

Let S(n) be the shortest length of a word on n symbols containing every permutation as a contiguous block.
For all sufficiently large n,

    S(n) ≤ n! + (n−1)! + (n−2)! + 2(n−4)! + 1833 (n−4)! n^(−2/13).

This holds for every **n ≥ 141089932134383763795094681710210024888237833** (about 1.41 × 10⁴⁴).
The same theorem gives the lower bound obtained by subtracting the error term.

The [Almanac theorem](AlmanacSolution.lean) constructs a covering word at or below the upper endpoint.
That estimate comes from the [Round 4 construction](Round4/Main.lean). Every covering word meets the lower
endpoint by [the existing Theorem B](upstream/lean/ConstAsym/Remainder8.lean), which bounds the deficit
below the center by 2(n−5)! for n ≥ 7.

The [paper](paper/main.pdf) explains the construction and derives the exponent, constant, and threshold. Its [LaTeX source](paper/main.tex) is included.

## Building

Use the pinned Lean 4.35.0 toolchain and Mathlib revision in the manifest.

```sh
lake build AlmanacSolution +Round4.Audit
lake env lean Round4/Audit.lean
```

The batch contains one custom error-term result. Its proof uses the cyclic rows from
[one sparse stage](Round4/SparseBlock.lean), [the sparse schedule](Round4/SparseEpoch.lean)
and [the dense tail and joined word](Round4/DenseEndpoint.lean).

The source under [upstream](upstream/) comes from the [pinned superpermutation
formalization](https://github.com/jaypantone/2026-10-superpermutation-asymptotics/tree/882721e53a9e4927dba06921a5efb8e817563464). Each included Lean file is byte-for-byte
identical to the corresponding Git object. The project’s [compatibility module](Lean435Compatibility.lean)
uses the pinned Mathlib definition of `List.getD_eq_getElem` for both proof libraries. The [upstream notices](upstream/NOTICE)
and licenses accompany those sources. Mathlib and its standard dependencies are pinned in the manifest.
