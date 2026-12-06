# MathematicalLibrary — research and verification instructions

## Scope and purpose

The sole current objective is faithful Lean 4 replication of published mathematical and economic results, starting with Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language Models*, arXiv:2502.07736v2 (2026). Recreate the authors' proofs as written, in their logical order and under their stated hypotheses. Alternative proofs, generalizations, weaker conditions, and duopoly extensions are deferred until the researcher explicitly authorizes a separate research task.

## Research integrity

- REP: preserve published theorem statements, hypotheses, definitions, and the authors' proof strategy. Cite the paper version, result, page, and relevant equation or appendix passage in each module.
- Do not develop alternative proofs (ALT), generalizations, or extensions (EXT) during replication. Preserve existing work of those kinds without importing it as a substitute for the authors' arguments. Record possible future directions only if explicitly requested.
- Add auxiliary lemmas only as needed to formalize the authors' argument. Where the source omits a calculation or technical justification, supply the minimal faithful completion and label it as such. If the source has a gap or inconsistent assumptions, report it and obtain approval before making substantive repairs.
- Explain any omitted technical arguments supplied by the formalization. Distinguish an author's stated assumption from an additional hypothesis, a derived condition, or an unresolved gap.
- Do not silently strengthen assumptions, weaken conclusions, redefine economic primitives, or use inconsistent assumptions to prove a result. Obtain researcher approval for substantive changes to mathematical statements or proof strategy.
- Do not claim novelty or source fidelity solely from successful Lean compilation.

## Lean implementation

- Keep the existing namespace and modular dependencies; reuse verified results.
- Use the pinned lean-toolchain and lake-manifest.json. Do not update dependencies as a debugging tactic.
- Inspect local Mathlib and MathEconLib signatures before guessing lemma names.
- Never introduce sorry, admit, sorryAx, new axioms, or artificial assumptions to close goals.
- Include #print axioms audits for public results. Allow only the standard axioms propext, Classical.choice, and Quot.sound; any other dependency requires explicit review.
- Build the changed module explicitly with lake build "+MathematicalLibrary.Papers.BergemannBonattiSmolin2026.<Module>". The root library currently does not import all paper modules.
- Verify build exit status and axiom output. A proof is not verified until its build and audit pass. Record failures honestly.

## Repository workflow

- Work on a research or feature branch; do not merge into main without researcher approval.
- Keep changes narrowly scoped, preserve existing work, and do not rewrite history.
- Provide meaningful commit messages and a report of files changed, source correspondence, build commands/results, assumptions, and outstanding blockers.
- Keep private research materials private. Do not publish or deploy documentation publicly without approval.

## Current BBS priority

Complete Lemma 3 using Appendix A's separate inference and fine-tuning unit-cost indices, separate homogeneous scaling, reduced scalar minimization, explicit optimal outputs and token allocations, cost formula, and the zero-degree fine-tuning case. The alternative joint-scaling proof is not a dependency of REP. Boundary regularity requirements must be explicit. Continue replicating the published results; do not begin any extension unless separately authorized.

## Branch scope: research/chade-swinkels-2021

The researcher has authorized a separate first-stage CS2021 replication and
BBS–CS compatibility investigation. On this branch, use the original CS
Section 3 primitives and assumptions, preserve the original institutions,
reuse verified scalar screening, and isolate the local sorting argument.
BRIDGE deductions about cost crossings and failed hypotheses are explicitly
permitted in the separate Compatibility directory. No new oligopoly game,
ALT, GEN, or EXT proof is authorized yet. Do not edit the BBS replication
or pinned dependencies. For local verification, use
`lake build "+MathematicalLibrary.Compatibility.BBS_ChadeSwinkels.InitialBatch"`.
The earlier BBS branch remains the verified reference checkpoint.

## Authorized extension scope, 2026-12-02

The researcher has now explicitly authorized the focused crossing-cost
extension. This supersedes the earlier prohibition on GEN/EXT for this
branch only. Preserve the verified BBS and CS base code. Keep the new
GEN/EXT application under Research/CrossingCostScreening. Document any
technical alternative to the source proofs; in particular, the new AE
no-poaching result is not a faithful pointwise replication of Proposition 3.
Build target: MathematicalLibrary.Research.CrossingCostScreening.Main.
No merge to main, dependency changes, or claims of verification without
a successful build and axiom audit. No claims of equilibrium existence
or novelty absent separate proof and literature audit.
