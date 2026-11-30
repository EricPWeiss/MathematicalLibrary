# MathematicalLibrary — research and verification instructions

## Scope and purpose

Lean 4 formalization of mathematical and economic theory. Current priority: faithfully replicate Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language Models*, arXiv:2502.07736v2 (2026), then develop a heterogeneous-provider duopoly extension informed by Johnson–Myatt (2006), Chade–Swinkels (2021), Jullien (2000), and Rochet–Stole (2003).

## Research integrity

- REP: preserve published theorem statements, hypotheses, definitions, and the authors' proof strategy. Cite the paper version, result, page, and relevant equation or appendix passage in each module.
- ALT: label alternative proofs of existing results separately. Do not silently substitute them for REP.
- EXT: label genuinely new theorems, weaker hypotheses, and original economic models separately. Do not attribute them to the paper.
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

Complete Lemma 3 using Appendix A's separate inference and fine-tuning unit-cost indices, separate homogeneous scaling, reduced scalar minimization, explicit optimal outputs and token allocations, cost formula, and the zero-degree fine-tuning case. The alternative joint-scaling proof is not a dependency of REP. Boundary regularity requirements must be explicit. After replication, prioritize results needed for duopoly rather than unrelated generalizations.
