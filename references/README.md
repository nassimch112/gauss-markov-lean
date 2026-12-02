# References

## Main source (phase 1 matches it exactly)
D. A. Freedman, *Notes on the Gauss-Markov theorem*, 15 November 2004.
https://www.stat.berkeley.edu/~census/GaussMar.pdf
(PDF not stored here: automatic download returned HTTP 403. Save it manually as `GaussMar.pdf` in this folder if you want a local copy.)

Assumptions (*): E(ε|X) = 0, cov(ε|X) = σ²Iₙ, X fixed.
Vector version: OLS is BLUE: for any other linear unbiased β̃, cov(β̃) − cov(β̂) is non-negative definite;
and equal covariance implies β̃ = β̂.

### Paper step -> Lean lemma (Basic.lean)
| Paper step | Lean |
|---|---|
| unbiased ⇔ MX = I | `unbiased_iff` |
| M₀ = (X'X)⁻¹X' | `olsMap` |
| DX = 0 | `sub_mul_eq_zero` |
| M₀D' = 0, DM₀' = 0 | `ols_transpose`, `sub_mul_ols_transpose` |
| MM' = M₀M₀' + DD' | `mul_transpose_decomp` |
| DD' non-negative definite | `posSemidef_mul_transpose_self` |
| cov(β̃) ≥ cov(β̂) | `gauss_markov` |
| equality ⇒ D = 0 (diagonal of DD') | `gauss_markov_unique` |
| OLS is unbiased / cov = σ²(X'X)⁻¹ | `ols_unbiased`, `ols_mul_transpose` |

Phase 1 (matrix core) corresponds to steps 1–7 with cov(MY) = σ²MM' taken as given.
Phase 2 will formalize cov(MY) = σ²MM' and the probabilistic setup.

## Phase 2 source (scalar form)
D. A. Freedman, *Yet Another Proof of the Gauss-Markov Theorem*, Statistics 215, September 2006.
https://www.stat.berkeley.edu/users/census/GaussMr2.pdf
Scalar version per linear combination c'beta: var(gamma~) >= var(gamma^), equality forces gamma~ = gamma^. Matches phase 2's per-direction statement (not downloaded).

## Other sources found (not used yet)
- Lecture notes, UW-Madison Stat 849, Ch. 4 (Theorem 8, full-rank case): https://pages.stat.wisc.edu/~st849-1/lectures/Ch04.pdf
- G. Sagnol, Lecture #3 notes (scalar form Var[ζ̂] ⪰ σ² Kᵀ(AᵀA)⁻¹K): https://www.zib.de/userpage/sagnol/uploads/optdes/03_GaussMarkov.pdf

## Related Lean work (checked 2026-11-26)
- facebookresearch/atlas-lean, `MathlibExt/Probability/Statistics/GaussMarkov.lean` (commit 390f16a): a matrix-only
  theorem `gaussMarkov_covariance_minimality` (B * X = 1, and A * X = 1 implies A * Aᵀ - B * Bᵀ is PSD, hypothesis
  `IsUnit (Xᵀ * X)`). No error model, no uniqueness, no probability. This overlaps phase 1's `gauss_markov`.
  https://github.com/facebookresearch/atlas-lean/blob/390f16a8fa405a15e69db5abce60d5b8021f2598/MathlibExt/Probability/Statistics/GaussMarkov.lean
- NOT yet read (fetch was rate limited): https://github.com/ethanxli/lean-regression and
  https://github.com/Jiyuan-Tan/CausalSmith/blob/a7085d88d2e4b30003db7097ca374f4718da0f01/Causalean/Stat/LinearModel/GaussMarkov/OLS.lean
