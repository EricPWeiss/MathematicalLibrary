# Crossing-cost screening — proposed theoretical extension

Status: mathematical proof draft committed 2026-12-02; Lean compilation
and axiom verification pending. The 33-declaration base checkpoint
fc6f490 is locally verified. Do not equate this new draft with a clean build.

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
