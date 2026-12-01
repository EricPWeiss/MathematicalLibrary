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
The initial batch contains 33 public theorem audits. A clean build
and clean axiom audit are still required; none of these new declarations
is represented as verified yet.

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
tie-interval characterization. Some source proofs require the supplemental
material, not included in the uploaded main article.

For the BBS mapping, equal zero costs and distinct exponents obstruct
global strict increasing differences in either firm ordering. The zero
right derivative of cost also contradicts the CS lower interiority
condition when h(0)>0. These are failures of sufficient hypotheses,
not counterexamples to equilibrium sorting. The later research question
is whether weaker conditions suffice without changing the economic
environment. Single crossing of total cost alone is not being asserted
as a generalization of every CS assumption.

No original oligopoly extension is implemented. No claim of novelty is made.
