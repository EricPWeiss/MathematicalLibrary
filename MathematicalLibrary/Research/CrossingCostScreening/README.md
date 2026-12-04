# Crossing-cost screening — proposed theoretical extension

Status: the original extension built locally (9090 jobs, 22 reported
extension theorem axiom audits clean). New scalar-type and convexification
modules added 2026-12-04 await compilation and axiom audit; the linter
cleanup also needs a regression build.

## Economic model

Exclusive simultaneous menu competition as in Chade–Swinkels (2021),
with scalar buyer payoff theta Q - t and BBS (2026) power cost
C_i(Q) = kappa_i Q^beta_i, kappa_i > 0, beta_i > 1, Q >= 0.
Firm indices are ordered by strictly decreasing exponents.
A positive continuous type density is used. No new outside option is
added. The result is not a claim about unrestricted multi-model purchases.

## Main mathematical results

1. The source's strict increasing differences imply PositiveSingleCrossing,
   a strict sign-crossing condition on positive actions. The converse fails:
   costs Q^3 and Q^2 are a witness, verified in Examples.lean once compiled.
2. Every feasible IC profile has integrable profits under continuity of
   combined values on nonnegative actions and the density on [0,1].
3. A best response has nonnegative profits on winning contracts a.e.
4. In Nash equilibrium, a distinct rival cannot earn strictly positive
   profit by copying a winning contract, a.e.
5. On a common full-measure set of types, a reverse assignment from
   firm j to firm i<j at positive quality can only use equal actions.
6. In BBS, the common action must be exactly the pairwise cost crossing,
   and both transaction profits are zero. Zero quality also has zero
   transfer and zero profit when there is a distinct rival.
7. For any distinct rival j, incumbent i's transaction profit is between
   zero and C_j(Q)-C_i(Q). Positive-profit reverse assignments are impossible.

Thus the local sorting property does not require globally ordered
marginal costs or the CS lower-interiority assumption. The result is a
necessary condition for Nash equilibrium, not the full original PS
characterization, and it does not assert existence, participation,
uniqueness, or that both firms have nonempty markets.

## Proof provenance and scope

- MenuRegularity / ProfitIntegrability: Section 3, elementary IC bounds,
  measurability and integrability of original menus.
- ProfitableMenus / PositiveProfits: supplement S1.1, Proposition 5.
  Use closure of profitable supporting contracts for attainment instead
  of normalizing subgradient selections; use a zero-profit constant menu
  in the empty case instead of the original first-best zero-profit menu.
  These technical variants are explicit; the deletion and improvement
  argument is unchanged.
- NoPoaching: main Appendix A.2, Proposition 3. Pooled-menu pruning and
  uniform epsilon surplus shift, but choose the most profitable winning
  contract for each candidate poacher. This is a technical alternative
  to the source's common one-sided pooled action. The theorem is AE,
  not the source's pointwise Proposition 3; do not mark the latter as
  fully replicated.
- SortingTheorem / BBSApplication / Examples: new generalization and
  application, separate from the published-paper files.

The exact original QPS/PS, NEO, IO, OB and stacking/existence theorems,
and outstanding BBS replication obligations, are not completed here.
A nonvacuous pure-strategy equilibrium example in the crossing-cost
game, the treatment of nonexclusive contracting, and literature novelty
remain open. The example in Examples.lean only witnesses strict weakening.

## Build and audit

```powershell
git switch research/chade-swinkels-2021
git pull --ff-only
lake build "+MathematicalLibrary.Research.CrossingCostScreening.Main" 2>&1 | Tee-Object -FilePath crossing-cost-build-log.txt
$LASTEXITCODE
```

All new public theorem declarations carry individual #print axioms checks.
Require exit code 0 and no sorryAx/custom axioms before reporting verified.
Build failures, if any, must be repaired without silently changing hypotheses.

## Scalar bridge and convexification (2026-12-04)

- Compatibility/BBS_ChadeSwinkels/ScalarTypeBridge.lean: BBS Proposition 2
  and Eq. (7), applied to every provider with the same inference exponent.
  Different token dimensions and fine-tuning technologies are allowed.
  Payoff and pairwise contract-choice equivalence, scalar type bounds,
  pushforward support, and realization by constant buyer profiles.
  The population aggregator's measurability and the scalar law's positive
  continuous density are explicit assumptions; neither is implied by
  technology. This is the exclusive-contract payoff/type bridge, not
  equivalence to the BBS multi-homing game or a proof of equilibrium
  existence. The production-cost reductions remain in the BBS modules.

- Convexification.lean: supporting-price certificates, a strict midpoint
  chord obstruction and a quantitative first-best surplus loss bound.
  The new Nash deviation lemma shows that if a provider can generate
  match surplus strictly above pooled buyer utility at a positive type,
  its equilibrium expected profit is strictly positive (a constant IC
  contract suffices on an interval of positive measure). Hence a realized
  strict midpoint chord gap at a good type implies positive expected
  profit for at least one of the chord endpoint providers. If every
  firm earns zero expected profit, the realized cost has an affine
  support at the consumer's type. This is a conditional contact theorem,
  not a claim that such equilibria exist. A concrete constant-menu
  profile satisfies PP, NP, and IC at a noncontact quality but is not
  Nash. Unconditional Nash convex-envelope contact or a genuine Nash
  counterexample remains open.

These are draft proofs, with axiom audits, included in Main.lean.
No existing economic hypotheses or theorem statements were changed.
