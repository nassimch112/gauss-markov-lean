# PROGRESS — Gauss–Markov (matrix core) in Lean 4 + Mathlib

Status: step 1 (blueprint) done; four fidelity flags confirmed. Step 2 done: Basic.lean compiles (lake build OK 2026-11-24, 9 sorries, only linter/sorry warnings). Step 3 (user review of statements) in progress. L8 `ols_unbiased` and `gauss_markov_unique` added 2026-11-24, recompiled OK; statements approved by user. Step 4 DONE 2026-11-24: phase 1 fully compiled, no sorries (every lemma on attempt 1). `#print axioms` check added at end of Basic.lean, pending user build output. Remaining: phase 2 (probabilistic wrapper, deferred), reference paper in references/, optional cleanup (rename Basic.lean, silence linters).

## Workflow
1. Prose blueprint  -> BLUEPRINT.md            [done]
2. Statements with `sorry`, compiling           [done: GaussMarkov/Basic.lean, builds]
3. User reviews statements                      [done, approved 2026-11-24]
4. Fill sorries one at a time                   [in progress: L1 done]

## Lemmas
| # | name | status |
|---|------|--------|
| L0 | isUnit_gram_of_injective | DONE (compiled 2026-11-24, attempt 1) |
| L1 | ols_mul | DONE (compiled 2026-11-24, attempt 1) |
| L2 | unbiased_iff | DONE (compiled 2026-11-24, attempt 1) |
| L3 | sub_mul_eq_zero | DONE (compiled 2026-11-24, attempt 1) |
| L3b | ols_transpose (new helper: C₀ᵀ = X(XᵀX)⁻¹) | DONE (compiled 2026-11-24, attempt 1) |
| L4 | sub_mul_ols_transpose | DONE (compiled 2026-11-24, attempt 1) |
| L5 | mul_transpose_decomp | DONE (compiled 2026-11-24, attempt 1) |
| L6 | posSemidef_mul_transpose_self | DONE (compiled 2026-11-24, attempt 1); wraps Mathlib `Matrix.posSemidef_self_mul_conjTranspose` (found in Mathlib/LinearAlgebra/Matrix/PosDef.lean; conjTranspose = transpose over ℝ) |
| L7 | ols_mul_transpose (optional) | DONE (compiled 2026-11-24, attempt 1) |
| L8 | ols_unbiased (OLS must itself be in the class) | DONE (compiled 2026-11-24, attempt 1) |
| Unique | gauss_markov_unique (optional, last) | DONE (compiled 2026-11-24, attempt 1) |
| Main | gauss_markov | DONE (compiled 2026-11-24, attempt 1) |

## Decisions (CONFIRMED by user 2026-11-23)
- Hypothesis X full column rank stated as `Function.Injective X.mulVec`; bridge lemma L0 gives `IsUnit (Xᵀ * X).det`.
- Unbiasedness stated as `∀ β, C *ᵥ (X *ᵥ β) = β`; L2 shows equivalent to `C * X = 1`.
- Conclusion: `(C * Cᵀ - olsMap X * (olsMap X)ᵀ).PosSemidef`. σ² dropped in phase 1 (user confirmed).
- Phase 2 (scalar-variance probabilistic wrapper): deferred; user wants phase 1 finished first, then phase 2 added later.

## Decisions added 2026-11-24 (user approved)
- Add `ols_unbiased` (otherwise the theorem is only a lower bound, not 'best').
- Add `gauss_markov_unique` as optional last lemma; drop if it resists.
- No source paper chosen yet; theorem scope is our own choice. Reference to be added to references/ later.

## Open fidelity flags
- Matrix core is the algebraic heart, not the full statistical theorem.
- ℝ only; sizes are `Fin n`, `Fin p`.

## Verified in local Mathlib source (grep, v4.36.0 pin)
- `Matrix.posSemidef_self_mul_conjTranspose`, `Matrix.nonsing_inv_mul`, `Matrix.mul_nonsing_inv` (take `IsUnit A.det`), `Matrix.transpose_nonsing_inv` exist.
- Not yet checked: bridge for L0 (rank/injective of XᵀX).

## Dead ends
(none yet)

## Environment
- lake exe cache get + lake build done by user (Windows). Project created at GaussMarkov/ (Lean v4.36.0, Mathlib v4.36.0). Remaining on user side: `lake exe cache get`, `lake build`.
- Claude's shell is a Linux VM, cannot run the user's Windows Lean; Mathlib source is greppable, compilation is not (yet).

## Cleanup done 2026-11-25
- Draft.lean renamed to Basic.lean (replaced the template); GaussMarkov.lean imports Basic and Probabilistic; header linter silenced; module docstring added. `#print axioms` lines kept at end of Basic.lean.
- references/README.md: main source = Freedman, *Notes on the Gauss-Markov theorem* (2004); matches phase 1 incl. uniqueness. PDF download got HTTP 403, so no local PDF (user may save it manually).

## Phase 2 (started 2026-11-25)
- Blueprint appended to BLUEPRINT.md. Statements in GaussMarkov/Probabilistic.lean, NOT yet compiled.
| # | name | status |
|---|------|--------|
| P0 | dot_mulVec_eq (helper) | DONE (compiled 2026-11-26) |
| P1 | est_obs_eq | DONE (compiled 2026-11-26) |
| P2 | integral_est | DONE (compiled 2026-11-26) |
| P3 | variance_est | DONE (compiled 2026-11-26) |
| PMain | gauss_markov_variance | DONE (compiled 2026-11-26) |
- Phase 2 fidelity flags approved by user 2026-11-25 (all five, incl. per-direction scalar form, X fixed, explicit 0 ≤ σ2). Proofs written in one batch; First build 2026-11-25: Basic.lean axioms OK for gauss_markov and gauss_markov_unique ([propext, Classical.choice, Quot.sound], no sorryAx). Probabilistic.lean: statements and all other proofs elaborated up to the only error (memLp_finsetSum' returns a sum of functions; switched to memLp_finsetSum). Rebuild pending; later errors, if any, are not yet visible.

## Status 2026-11-26: PHASE 1 AND PHASE 2 COMPLETE
- lake build succeeds, no sorries anywhere. Phase 1 axioms: [propext, Classical.choice, Quot.sound] for gauss_markov and gauss_markov_unique.
- Phase 2 (Probabilistic.lean) compiled after one fix (memLp_finsetSum' -> memLp_finsetSum). `#print axioms GaussMarkov.gauss_markov_variance` added; output pending user build.
- Not formalized (by decision): uniqueness in the probabilistic setting; random design; affine estimators; general fields.

## Related work 2026-11-26
- Phase 1 final axioms check passed for all three main theorems (gauss_markov, gauss_markov_unique, gauss_markov_variance).
- Found prior Lean matrix-core Gauss–Markov in facebookresearch/atlas-lean (see references/README.md). So 'first' claim is NOT safe. Two other links from the user still unread (rate limit).
