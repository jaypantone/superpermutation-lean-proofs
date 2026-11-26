# Superpermutation Lean proofs

Let $S(n)$ be the minimum length of a word containing every permutation of $n$ symbols as a contiguous block. The two Lean proofs below bound the error $|S(n)-B(n)|$, where

$$
B(n)=n!+(n-1)!+(n-2)!+2(n-4)!.
$$

| Error bound | Valid for | Submission branch | Lean statement at the verified commit |
| --- | --- | --- | --- |
| $1833\,(n-4)!\,n^{-2/13}$ | $n \ge 141089932134383763795094681710210024888237833$ | [almanac/error-2-13](https://github.com/jaypantone/superpermutation-lean-proofs/tree/almanac/error-2-13) | [bb3c559](https://github.com/jaypantone/superpermutation-lean-proofs/blob/bb3c55996bc296f5192c21f2c798eef4173f7641/AlmanacSolution.lean) |
| $400\,(n-4)!\,n^{-1/61}$ | $n \ge 8\cdot 10^{12}\cdot 352^4\cdot 6^{61}$ | [almanac-submission](https://github.com/jaypantone/superpermutation-lean-proofs/tree/almanac-submission) | [882721e](https://github.com/jaypantone/superpermutation-lean-proofs/blob/882721e53a9e4927dba06921a5efb8e817563464/AlmanacSolution.lean) |

Each submission branch is a standalone Lake project. Its root `AlmanacSolution.lean` gives the public statements. Run `lake build AlmanacSolution` on that branch to check them.

The earlier release also proves the asymptotic upper coefficient $2$ at the $(n-4)!$ scale. The Almanac lists its two results as [bound 41](https://superpermutations.com/b/41) and [bound 42](https://superpermutations.com/b/42). Its [release notes](README-asymptotics.md) and [manuscript](paper/manuscript.pdf) are on this branch.
