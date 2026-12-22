# Formal verification map

Use [verify.sh](verify.sh) in the environment specified in the [README](README.md). [Compiler output](results/lean.txt) records the clean build. All 17 local modules passed with warnings treated as errors. The reported axiom closures contain only propext, Classical.choice and Quot.sound. The files import mathlib and local modules, with no new axioms or admitted proofs.

## End-to-end upper bound

**Menu.power** in [Power.lean](Power.lean) is the main statement. Let X be a finite item type with decidable equality and I a finite nonempty head type. A row in the Lean encoding collects all scores at one item. Index none denotes the student and some i denotes head i. Every entry must be strictly positive.

For n = card X and H = card I, assume 1 ≤ k, 4k + 2H ≤ m ≤ n and e ≥ 0. On every nonempty S of size at most m the TV in [TV.lean](TV.lean) must be at most e. It sums absolute differences after summation over heads and divides by 2H. The competing sets A and Z have size k. Z maximizes student score sum among all such lists. This is equivalent to maximizing full student probability since its denominator is common. A may be any competitor, including a teacher winner.

The conclusion bounds max(0, coverage(A) − coverage(Z)) squared by constant(I) times (n/m) cubed times e squared. Coverage is the arithmetic mean of the heads' probabilities. The scalar constant uses only H. Taking a nonnegative square root gives the claimed exponent. [Menu.ranking](TV.lean) also supplies a parameterized version. No full-rank, head-separation, conditioning, margin or no-tie hypothesis is imposed.

| Stage | Verification |
| --- | --- |
| [Pivot](Pivot.lean) | Select at most H + 1 pivots, controlling every real linear functional on the block vectors. The elimination proof has multiplier 3 to the power H + 1. |
| [Moments](Moments.lean) | The five unnormalized aggregate tests imply second-moment, cross-moment and weighted disagreement bounds. The general ratio cap changes constants from the paper. |
| [Fusion](Fusion.lean) | Combine blocks by a rational remainder estimate and squared deviations. |
| [Local](Local.lean) | Produce all local hypotheses from tests on a core, pivot events, additions and deletions. |
| [Blocks](Blocks.lean) | Partition a finite complement and manipulate masses and events. |
| [Transfer](Transfer.lean) | Select the core, check all sizes and transfer the ordering. Menu.topK starts at event errors. |
| [TV](TV.lean), [Power](Power.lean) | Derive the event errors from half the L1 distance and remove the free scale by a least positive integer argument. |

## End-to-end matching family

**Menu.Example.scaled** in [Lower.lean](Lower.lean) quantifies over m ≥ 1, integer D ≥ 8 and h ≥ 0. It supplies n = m D² + 2 items, H = h + 3 heads and a positive tolerance e = 1600/(H D⁴). The term Heads (Fin h) adds three distinguished heads by nested Option types. The proof verifies strict positivity, all short-menu TV tests, a teacher-optimal singleton A and a student-optimal singleton Z with loss at least e D³/9600. It handles each ordinary item in the finite-set sum. The shared score of the two leading items under the student is 1/2. The exhibited student choice is a valid tie choice.

[Witness](Witness.lean) supplies rational identities, inequalities for both one-leader and two-leader menus, and the full-length gap. Menu.Example.table lifts them to finite tables and arbitrary additional neutral heads. This lower family takes ordinary totals 1, 2, 3 on the first three heads. It uses a different normalization from the small constants in Section 8.

Fixing any m ≥ 4 + 2H and sending D to infinity proves optimality, since D² ≤ n/m ≤ D² + 2. This last asymptotic inference and the strict perturbation argument are written in the paper. The Lean lower family itself makes no asymptotic or strict-winner assertion.

## Additional results and boundaries

- [Two](Two.lean) proves the linear extrapolation inequality from a centered base and its one-block extensions. The two-head menu reduction is in Section 3.
- [Ranges](Ranges.lean) checks the fine and coarse estimates from aggregate moment bounds. The substitutions into the joint envelope are analytical.
- [Dual](Dual.lean) checks the ratio comparison, deletion identities and the square system inversion under the stated quantitative tests. [Batches](Batches.lean) checks the shared denominator and batch summation inequalities. The full dimension argument, partitions and all list-size regimes of Sections 9–9.5 have not been linked into a Lean theorem.
- [Triples](Triples.lean) checks the paired column moments, positive derivative factor and fourth-order expansion. [Rigidity](Rigidity.lean) proves the obstruction from the three coefficient equations. [Five](Five.lean) checks the expanded identities, cancellation and slope for the seven-head example. Extracting those coefficients from the menu template, the other fixed-slot families and the Taylor estimates remain analytical.
- The real-score theorem does not formalize model execution, finite precision, empirical generalization, arbitrary weighted variants, concentration refinements or an inference cost model.
