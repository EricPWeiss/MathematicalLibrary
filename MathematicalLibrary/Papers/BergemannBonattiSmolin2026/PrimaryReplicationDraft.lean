import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MultiModelUtilityLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.EfficientAllocationPayoffLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MonopolyMenuTheorems
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.GeneralCostShapeLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FringeGlobalCutoffs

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
* ExplicitFringeCutoffLemmas: equations (46), (48), pointwise candidate classification.
* FringeScreeningLemmas: fixed-quantity type envelope, weak single crossing,
  diagonal marginal integrability, sufficient IC/IR of the MHR candidate.
* FringeNecessaryEnvelope: necessary envelope for arbitrary IC menus.
* FringeProfitTheorems: equation (32), rent identity, global profit comparison.
* FringeGlobalCutoffs: existence of the open three regions under MHR.
* GeneralCostShapeLemmas: Lemma 1 positive-target cost shape, zero cost,
  and the Inada ray inequality (conditional on general attainment where needed).

Outstanding, even if this batch compiles:
* Proposition 3: complete Lemma 1 general attainment, zero-endpoint
  convexity and derivative, existence and
  ironing for irregular virtual types. The regular comparison is
  conditional on the published FOC and analytic obligations.
* Proposition 6: discharge integrability and density representation
  for the selected schedule and admissible competitors.
* Lemma 4: audit the zero-fringe-price boundary in the source.
* Proposition 7: necessary envelope, profit identity and three-region
  theorem now drafted; verify the new modules. Discharge analytic
  integrability obligations for the admissible mechanism class, and
  audit exact endpoint/tie conventions (the open-region statement is
  deliberate).
* Lemma 2: exact-budget interpretation at zero valuation mass.
* Final hypothesis/source audit of all results.
* Proposition 1, Proposition 4 and appendix-only results are
  not claimed as replicated by this primary competitive batch.

No duopoly extension is imported or implemented here.
-/
