import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MultiModelUtilityLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.EfficientAllocationPayoffLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MonopolyMenuTheorems
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FringeThresholdLemmas

/-!
# Primary replication batch — BBS2026

This is a build target, not a theorem asserting full source fidelity.

Verified before this batch: Proposition 2, Lemmas 2–3, Proposition 5,
and the allocation portion of Proposition 6.

First-draft modules:
* ScreeningReplication: IC, envelope and normalized expected payment.
* MonopolyProfitLemmas: unnormalized payment and profit identities,
  optimality comparison, Proposition 6 IC/IR.
* MonopolyMenuTheorems: Proposition 3 general convex-cost FOC and
  regular-case Proposition 3/6 comparisons.
* FringePayoffLemmas: Lemma 4 under positive fringe price.
* LeaderFringeOptimizationLemmas: Proposition 7 pointwise optimizer,
  sublinear crossing argument under MHR.
* FringeThresholdLemmas: outside-option derivative and monotonicity.

Outstanding, even if this batch compiles:
* Proposition 3: general cost properties from Lemma 1, existence and
  ironing for irregular virtual types. The regular comparison is
  conditional on the published FOC and analytic obligations.
* Proposition 6: discharge integrability and density representation
  for the selected schedule and admissible competitors.
* Lemma 4: audit the zero-fringe-price boundary in the source.
* Proposition 7: derive (32) from nonseparable IC, IR and the envelope
  identity; exact cutoff equations (46), (49), existence and tie cases.
* Lemma 2: exact-budget interpretation at zero valuation mass.
* Final hypothesis/source audit of all results.
* Proposition 1, Lemma 1, Proposition 4 and appendix-only results are
  not claimed as replicated by this primary competitive batch.

No duopoly extension is imported or implemented here.
-/
