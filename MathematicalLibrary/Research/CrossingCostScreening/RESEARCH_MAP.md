# Research dependencies and equilibrium case analysis

Status (2026-12-04): core sorting extension previously compiled. Scalar
bridge, convexification and the new case/benchmark Lean modules await
compilation and axiom audits. The two additional paper-and-pencil
arguments below are not Lean theorems.

## Logical dependencies

```mermaid
flowchart TD
  B["BBS (2026), Eq. 7 / Prop. 2"] --> A["Common scalar type (draft)"]
  B2["BBS Lemma 3 / Eq. 21"] --> C["Provider power costs"]
  CS["CS (2021), §3"] --> G["Exclusive IC menu game"]
  CS2["CS §4.1.1–2 / Appendix / supplement"] --> PP["AE PP + NP"]
  G --> PP
  G --> M["Pooled IC: monotone quality"]
  A --> S["Scalar crossing-cost game"]
  C --> S
  G --> S
  C --> O["Strict increasing differences fails"]
  C --> SC["Positive sign-single-crossing"]
  PP --> E["Cost-efficient firm and profit bounds"]
  E --> SORT["Pairwise sorting, zero-profit reversals"]
  M --> SORT
  SC --> SORT
  C --> FB["First-best / monopoly convex envelope"]
  S --> D["Constant-contract deviations (draft)"]
  PP --> R["Relevance implies positive expected profits (draft)"]
  D --> R
  C --> R
  D --> Z["Zero industry profits imply cost support (draft)"]
  PP --> Z
  FB --> W["Chord-gap welfare bound (draft)"]
  W --> ZP["Chord gap implies a positive-profit provider (draft)"]
  D --> ZP
  PP --> ZP
  R --> EX["Cubic/quadratic uniform: both profits positive (draft)"]
  E --> IO["Conditional obstruction to standard IO boundary equations (draft)"]
  CS3["CS §4.1.5: extreme-firm IO"] -. "candidate only" .-> IO
  EX --> OPEN["Heterogeneous pure NE existence and gap contact: open"]
  IO --> OPEN
  G --> SYM["Identical quadratic costs: explicit Nash benchmark (draft)"]
```

Source: Bergemann, Bonatti and Smolin, arXiv:2502.07736v2, Eq. (7),
Prop. 2, Lemma 3, §5.1–5.2; Chade and Swinkels, Econometrica 89 (2021),
1265–1311, DOI 10.3982/ECTA17016, §3, §4.1.1–5, Appendix A.1–3,
supplement S1.1. Positive profits from relevance is already CS
Appendix A.1, Proposition 2; the adaptation here removes the
unneeded strict ordering and lower-interiority conditions.

## Case analysis: C1(q)=q³, C2(q)=q²/2, uniform types

First-best surpluses:
S1(theta)=2 theta^(3/2)/(3 sqrt(3)), S2(theta)=theta²/2.
Strict relevance on each side of theta_FB=16/27. The Lean draft
two_nash_both_positive uses rational subinterval witnesses, not the
closed-form formulas.

- Zero profits for both firms: impossible in this example.
- One zero-profit firm: impossible in this example.
- Both positive, all qualities on convex-envelope contact: open.
- Both positive, positive-measure noncontact qualities: open.

The lower convex envelope contacts the cost frontier on [0,4/9]
and [16/27,infinity); the strictly positive crossing is 1/2.
First-best switches at 16/27 in type space. No claim that this is
the competitive switching type.

### Conditional standard IO obstruction (Lean draft)

For the more general C1(q)=κ q³, C2(q)=k q², κ,k>0, write c=k/κ
for the cost crossing, x for the putative single interior boundary,
a,b for the limiting qualities on either side. Cost efficiency
requires a≤c≤b. If the unconstrained CS extreme-firm IO formulas
apply there, then 3κa²=2x and 2kb=2x−1 (uniform types).
Let d=κc²=kc. Then 2x≤3d and 2x−1≥2d, giving d≥1.
But x≤1 gives 2d≤1, contradiction. This is NOT a proof of
nonexistence; IO in this broader game, including ties and
constraints, has not been established.

### Candidate checks (paper-and-pencil, not formalized)

Constant contract pairs (q1,t1),(q2,t2):

1. Contact qualities: (.4,.07),(.75,.35); switching type .8.
2. Noncontact qualities: (.48,.112),(.56,.16); switching type .6.

Both satisfy PP and NP at every accepted contract and are IC.
Each firm wins positive measure and makes positive expected profits.
Neither profile is Nash. For the low firm add (0,t1−ε) to its
constant menu, choosing 0<ε<min(C1(q1), x q1). For θ<ε/q1 the
new contract is strictly preferred to the original and the rival;
the firm's margin increases by C1(q1)−ε. Above ε/q1 the original
contract and allocation are unchanged. Uniform types give a
strict gain. Thus even both positive profits plus PP, NP and IC
do not establish Nash in either contact branch.

### First-best allocation cannot be a Nash allocation (analytic)

Let U=max_i u_i be pooled buyer utility, S=max_i S_i be first-best
surplus. Both are convex Lipschitz on [0,1]: for U, each feasible
IC menu has bounded nonnegative qualities on [0,1], and for S,
the optimal qualities are bounded by 1. At differentiability
points of both functions, each winning action is a subgradient
of U, and a first-best action is a subgradient of S. If the
equilibrium allocation were first-best almost everywhere, U'=S'
almost everywhere, so S-U is a constant p. On the common good
set it equals transaction profit. For types tending down to
zero through that set, first-best qualities tend to zero.
The existing profit bound implies 0≤p≤C_other(q)−C_winner(q)
and the right side tends to zero. Hence p=0, implying both
expected profits zero, contrary to relevance. Conditional on
existence, first-best allocation must fail on positive measure.
This does not settle convex-envelope contact (distorted qualities
can still be on the contact set).

## Exact existence benchmark (Lean draft)

Both firms have C(q)=q²/2 and offer q(θ)=θ, t(θ)=θ²/2.
The menu is IC, earns zero profit, and gives utility θ²/2.
Any winning deviation must satisfy θq−t≥θ²/2, hence
t−q²/2≤−(q−θ)²/2≤0. Thus no unilateral deviation is profitable.
This is a genuine symmetric-game equilibrium, NOT a non-vacuity
witness for the strict heterogeneous-exponent extension.

## Portfolio ownership extension (draft, separate build)

`PortfolioOwnership.lean` introduces a nonempty finite technology
portfolio for each strategic owner. The cost frontier is a recursive
finite minimum, proved attained and continuous whenever each model's
cost is continuous on the action domain. This is the scalar reduced
exclusive-contract game: we do not model complementarities across
models or unrestricted purchasing from multiple providers.

The existing generic PP, NP and pooled IC results apply to the
owner-indexed environment. Cost efficiency and rent bounds compare
distinct owners, not different models of the same owner.
`portfolio_technology_efficiency` shows that a winning owner at a
good type has a model attaining the industry-wide minimum.

Example: A owns q^4 and (12/25)q^2; B owns (3/5)q^3.
For q>0 the strict cost-efficient owner is A exactly on
(0,3/5) union (4/5,infinity) and B exactly on (3/5,4/5).
Neither owner ordering satisfies positive single crossing.
On the Nash good set, positive winning qualities of A must lie
in the weak outer regions, and those of B in [3/5,4/5].
This establishes disconnected technological eligibility, not that
the three segments are all occupied in a Nash equilibrium.
The coefficients are illustrative, not empirical LLM estimates.

Source relationship: BBS Lemma 3 / Eq. (21); CS Section 3 and
Section 4.1.1–3, with common ownership in Section 5.3.4 as a
comparison. This is EXT rather than REP. The module assumes
least-cost single-model implementation of each scalar quality.
No new axioms or proof placeholders have been added. All public
results have explicit axiom audits; compiler verification is pending.

Build independently of the newer convexification/case modules:

```powershell
lake build "+MathematicalLibrary.Research.CrossingCostScreening.PortfolioOwnership"
```
