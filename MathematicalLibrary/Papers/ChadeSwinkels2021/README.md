# Chade–Swinkels (2021): replication and compatibility checkpoint

Source: Hector Chade and Jeroen Swinkels, *Screening in Vertical Oligopolies*,
Econometrica 89(3), 1265–1311, DOI 10.3982/ECTA17016.
The initial batch covers Section 3 (pp. 1270–1272) and the elementary
sorting argument in Sections 4.1.2–4.1.3 (pp. 1273–1274).
BBS base checkpoint: 594c6c45eeb58ac7bf0a8b19632a15ee8edf4b9b
(verified by the prior BBS CI and reported successful local build).

## Scope

- REP: original CS primitives, assumptions, menu coordinates, IC envelope,
  simultaneous exclusive menu competition and equal tie breaking.
- BRIDGE: separate BBS scalar payoff/cost correspondence and power-cost
  obstructions. These are deductions about primitives, not new equilibrium results.
- No ALT, GEN or EXT theorem is being pursued in this batch.
- BBS replication files, pinned dependencies, main and the earlier
  BBS branch are unchanged.

## Module map

| File | Source and content |
|---|---|
| Primitives.lean | Section 3, values, payoffs, surplus |
| Assumptions.lean | Section 3, CDF/density, log-concavity, smoothness, firm ordering, concavity, boundary derivatives, relevance |
| Menus.lean | Section 3, transfer/surplus coordinate correspondence |
| IncentiveCompatibility.lean | p. 1271, scalar IC and envelope with arbitrary initial rent; reuses BBS scalar screening |
| Equilibrium.lean | p. 1272, strategy, winning firms, equal tie rule, expected profit and Nash definition |
| SortingCore.lean | pp. 1273–1274, pooled IC, pointwise PP/NP imply efficient firm, strictly ordered efficient actions |
| ../../Compatibility/BBS_ChadeSwinkels/Correspondence.lean | scalar BBS payoff/cost mapping |
| ../../Compatibility/BBS_ChadeSwinkels/Obstructions.lean | total/marginal cost crossings, lower interiority and ordering obstructions |
| ../../Compatibility/BBS_ChadeSwinkels/InitialBatch.lean | consolidated build target |

## Local verification (PowerShell)

```powershell
git fetch origin
git switch --track origin/research/chade-swinkels-2021
lake build "+MathematicalLibrary.Compatibility.BBS_ChadeSwinkels.InitialBatch" 2>&1 | Tee-Object -FilePath cs-build-log.txt
$LASTEXITCODE
```

If the local branch already exists, use git switch research/chade-swinkels-2021
and git pull --ff-only instead of the tracking-branch creation command.
The initial batch contains 33 public theorem audits. The local build log
supplied 2026-12-02 reports 9081 jobs successful, exit code 0, and all 33
new declarations audited with only propext, Classical.choice, Quot.sound.
Verified code checkpoint: fc6f49054d0558f6b4166693c9539baf15e4b4bb.
Source fidelity and discharge of remaining economic hypotheses are distinct
from compilation.

## Source and compatibility audit

The original main CS game does not include an outside option beyond firms;
adding no-purchase would be a different model. The distribution is encoded
on [0,1] via its density integral. The right derivative at zero and the
upper derivative limit condition are given explicit conventions.
Review smoothness at the zero endpoint in light of the source's square-root
example. Prove first-best attainment, boundedness and uniqueness rather
than assuming that sSup represents an attained maximum.
Prove all strategy profiles have integrable profit before using the Nash
definition in a theorem; nonintegrable Bochner integrals must not be used
as economic payoffs. Verify equivalence to the surplus-menu formulation.

For the sorting proof, the local implications are:
1. Pooled IC implies nondecreasing winning action.
2. Nonnegative incumbent profit and nonpositive rival profit at the same
   action imply the incumbent is efficient at that action.
3. Strict increasing differences rule out reverse sorting at distinct
   actions.
The source proves the actual equilibrium PP/NP claims separately. We
have not established those claims, QPS, PS, the NEO refinement or
tie-interval characterization. The 18-page Econometrica supplement (ecta200263-sup-0001-onlineappendix.pdf)
was supplied by the researcher on 2026-12-02; both required sources are now
available in the conversation.

For the BBS mapping, equal zero costs and distinct exponents obstruct
global strict increasing differences in either firm ordering. The zero
right derivative of cost also contradicts the CS lower interiority
condition when h(0)>0. These are failures of sufficient hypotheses,
not counterexamples to equilibrium sorting. The later research question
is whether weaker conditions suffice without changing the economic
environment. Single crossing of total cost alone is not being asserted
as a generalization of every CS assumption.

No original oligopoly extension is implemented. No claim of novelty is made.

## Next REP proof dependency map (source audit, not a verified theorem)

1. ProfitIntegrability: IC implies bounded monotone action, continuous
   surplus and measurable transfer on [0,1]. Show measurable winner sets,
   bounded continuous primitive values on the action range, integrable
   profit for every profile and deviation. Establish pooled convex surplus,
   one-sided action conventions, and agreement of winning actions almost
   everywhere (not necessarily at kinks).
2. PositiveProfits: supplement S1.1, p. 1, Proposition 5. Formalize
   profit-maximizing subgradient selection up to null sets; closed safe
   types; attainment of a maximum of retained supporting lines (compactness
   of the type set alone does not establish this for discontinuous action
   selections); the empty-safe-set first-best fallback; agreement on retained
   offers; nonnegative payoff of all retained contracts; strict improvement
   in expected profit whenever loss-making accepted types have positive
   measure. Preserve equal tie breaking and audit endpoint conventions.
3. Positive aggregate profits: main Appendix A.1, Proposition 2, using
   relevance and first-best attainment. Distinguish from PP, which excludes
   negative transaction profits almost everywhere, not zero profits.
4. NoPoaching: main Appendix A.2, Proposition 3. Apply Proposition 5 to
   the pooled menu for a candidate firm; increase surplus uniformly by
   epsilon; show strict improvement on a positive-measure interval if
   two firms can profitably supply the pooled action. Compare integrals
   and handle one-sided endpoints and almost-everywhere action agreement.
5. Sorting: main Appendix A, QPS and PS. Use original strict ordering,
   PP/NP, relevance, and the original NEO refinement where applicable;
   prove interval structure and tie cases rather than only local ordering.
6. If full Theorem 1 is pursued: supplement S1.2 (Lemma 4 continuity),
   S1.3 (Lemma 22 integral identity, Lemma 1 relaxed optimization,
   Proposition 6 internal optimality), S1.4 (Proposition 7 optimal
   boundaries). Verify perturbed menus remain feasible and justify
   differentiation under the integral. Theorem 2 requires further
   sufficiency/existence work under stacking.

## Bridge gate

The existing correspondence and obstructions are verified. For the
proposed crossing-cost application, steps 1, 2 and 4 are the key missing
necessity arguments; step 3 and full sorting characterize the published
benchmark and are separate replication targets. Footnote 18 of the main
paper explicitly says PP and NP do not use relevance or supermodularity.
Audit the remaining hypotheses, in particular lower interiority, smoothness
at zero, and existence of a first-best fallback. Do not equate the
original PP (almost everywhere) with the pointwise premises of SortingCore.
No-purchase and exclusivity must be explicitly addressed in any application;
BBS Proposition 5 alone does not imply equilibrium exclusive purchasing.
Only after the REP proofs and assumption audit should a separate GEN/EXT
module establish the new conditional or equilibrium sorting result,
including boundary/tie cases and a nonvacuous example. No new economic
proofs or assumptions are introduced by this documentation update.
