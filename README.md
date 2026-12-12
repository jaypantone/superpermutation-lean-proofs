# Short superpermutations with error exponent approaching one third

Write S(n) for the shortest length of a word on n letters containing all n! permutations as consecutive factors. Put

    B(n) = n! + (n−1)! + (n−2)! + 2(n−4)!.

For every integer **n ≥ 2^50466870**, this project proves

    |S(n) − B(n)| ≤ (n−4)! n^(−1/3) exp(√(192 log 2 log n)).

The upper endpoint is the new result. The proof produces an ordinary covering word and accounts for the joins. The lower endpoint follows from the stronger existing Fritsch–Halfar estimate B(n) − 2(n−5)!. Here log denotes the natural logarithm. For any ε > 0 the new error is at most (n−4)! n^(−1/3+ε) when floor(log₂ n) is at least max(50466870, 192/ε²). The bound leaves a growing factor at the endpoint. The earlier [B-59](https://superpermutations.com/b/59) has exponent 2/13 and a much smaller threshold.

## Reading the proof

The [paper](paper/main.pdf) explains the estimates. The [source](paper/main.tex) is included. Let J be the largest even integer with 3J(J+1) + 18J ≤ floor(log₂ n). Use a field of order D = 2^(J(J+1)). The required period 2^J + 1 divides D + 1 because J + 1 is odd. The proof uses a short walk through a grid of dimension J + 2 to separate placement patterns even with a missing site. Allowing the sum of the positions to vary supplies a factor of order r, the number of letters on a line. That pays for drawing an alternating sum independently on each line. Visit the residents in one of two orders, advancing the assignments by one or three places. The second order allows a short burst of extra motion wherever needed. This restricts the dangerous slots at a given phase, saving a factor of r in the two simultaneous probability bounds. Three columns of cutoff positions share a single grid checksum. An estimate for the number of rows lost at resets makes the faster motion affordable.

The key additional estimate concerns two intersecting lines when all the stationary letters of one line are guards of the other. Inserting a cut affects a suffix of the ordered guard ranks. Taking the alternating sum limits a cut’s influence to one. A concentration estimate for translations of these contributions, transferred to a dense set of shapes, allows the alternating color to rule out most of the collisions left by the earlier sum test. The proof also allows 64 candidate slots in the same time window. This makes wide separation of all scaled coordinates unnecessary.

The estimates for simultaneous tests depend on J. Each additional test costs a factor bounded by 2^O(J) times r³/m, with m the current alphabet size. Growing J controls the polynomial prefactors without losing a fixed power of n.

* [The test parameters](Wave/Plan.lean), [the grid](Wave/Grid.lean) and [the field sizes](Wave/Window.lean) link the number of simultaneous tests to the alphabet.
* [Moment bound](Crest/Deviation.lean), [transfer](Crest/Transfer.lean), [occupancy](Crest/Occupancy.lean) and [averaging](Crest/Prune.lean) keep at least half the original family of shapes.
* [Ranks at guard positions](Crest/Static.lean), [unit advances](Crest/Orbit.lean) and [the measured color](Crest/Signal.lean) link equality of rows to a short list of residues.
* [One line](Crest/Line.lean), [the palette](Crest/Palette.lean), [uniformity](Crest/Uniform.lean) and [the joint estimate](Crest/Joint.lean) give the bound for all foreign lines.
* [Grid](Sweep/Grid.lean), [the lift](Sweep/Lift.lean) and [rigidity](Sweep/Rigidity.lean) handle the geometric checksum.
* [Seeds](Radius/Seeds.lean), [palette](Sweep/Palette.lean) and [supply](Sweep/Supply.lean) count the placements that remain.
* [Change of variables](Radius/Ranks.lean), [the modular minor estimate](Radius/Minor.lean), [colors](Radius/Tints.lean) and [the product estimate](Radius/Lines.lean) bound the probabilities of many flags occurring in one window.
* [Window bounds](Sweep/Windows.lean) and [survival](Sweep/Survive.lean) limit the deleted placements.
* [Motion](Radius/Motion.lean), [residues](Radius/Calendar.lean) and [the one-choice lemma](Radius/Forecast.lean) control the times of possible collisions.
* [Choosing the fast batches](Arrow/Hazards.lean), [building the clocks](Arrow/Launch.lean) and [executing the program](Arrow/Source.lean) turn the residue bounds into safe rows.
* [Comparing prefixes](Arrow/Profiles.lean), [decoding the signal](Arrow/Cutoff.lean) and [handling a missing entry](Sweep/Rigidity.lean) prove uniqueness for different shapes.
* [Translation](Arrow/Translate.lean) and [separation](Arrow/Same.lean) explain why distinct offsets can use independent schedules. [The cost calculation](Arrow/Cost.lean) counts actual rows.
* [Parameters](Sweep/Parameters.lean), [schedule](Sweep/Schedule.lean) and [construction](Wave/Construction.lean) give a word for the chosen field. [Rounding](Wave/Error.lean) and [the final estimate](Sweep/Upper.lean) give the bound for every n in the stated range.
* [The exact statement](Sweep/Almanac.lean) uses the Almanac definitions of words, coverage and factorials. [The batch entry point](AlmanacSolution.lean) proves the statement as the custom result AlmanacSubmission.explicit_third_with_remainder. [The comparison](Sweep/Comparison.lean) proves the result for every positive ε and checks strict improvement over both the fixed exponent 33/100 and B-59 throughout the new range.

## Building and checking

The manifest pins Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. In a clean project directory with these dependencies available, use the following commands.

    lake build AlmanacSolution +Sweep.Audit +Sweep.Comparison
    lake env lean Verification.lean

The second command lists the axioms for the batch theorem and its underlying results. The public batch scaffold also includes AlmanacStatement.lean and AlmanacChallenge.lean. Those two files are empty anchors for the checker. Neither is imported by the proof. The type checked here is the full quantified assertion displayed by Verification.lean.

The local check used a single Lean process at a time, building the dependency closure in order with a fresh directory for project outputs and a shared installation of the pinned Mathlib. It is independent of the hosted Almanac checks.

## Provenance

The new argument, manuscript and proof scripts were developed with AI under Jay Pantone’s direction. There has been no independent human review of the new argument. The Round4 library and the upstream proof sources come from Pantone's [previous bound](https://superpermutations.com/b/59). The [inherited notice](upstream/NOTICE), the [licenses](upstream/licenses/) and [source metadata](upstream/source-provenance.json) accompany those sources. The previous library supplies the assembly results, much of the sampling and repair theory and the final dense construction. The new modules are in Wave, Sweep, Radius, Arrow and Crest. See [changes](CHANGES.md) for the list of adapted Round4 and Quantitative files.

[Verification output](checks/verification.txt) gives the types and axioms printed by the local checker. To compare all 650 files in the dependency closure with the checked sources, run `shasum -a 256 -c checks/sources.sha256` from the directory containing this README. The build emitted linter and deprecation warnings in the proof libraries.
