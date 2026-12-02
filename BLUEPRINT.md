# Blueprint — Gauss–Markov, matrix core

Setting: X ∈ ℝ^{n×p}, full column rank. C₀ := (XᵀX)⁻¹Xᵀ (OLS map).
Estimator: β̂ = C y, C ∈ ℝ^{p×n}, unbiased iff C X = I.

Theorem: if C X = I then C Cᵀ − C₀ C₀ᵀ is PSD.

Proof:
- L0 full column rank ⇒ XᵀX invertible (xᵀXᵀXx = ‖Xx‖², so ker XᵀX = ker X).
- L1 C₀ X = (XᵀX)⁻¹ XᵀX = I.
- L2 (∀β, C(Xβ)=β) ⇔ C X = I (test on basis vectors).
- L3 D := C − C₀ ⇒ D X = 0 (L1 + hypothesis).
- L4 D C₀ᵀ = D X (XᵀX)⁻¹ = 0 (C₀ᵀ = X (XᵀX)⁻¹ as XᵀX is symmetric).
- L5 C Cᵀ = (C₀+D)(C₀+D)ᵀ = C₀C₀ᵀ + D Dᵀ (cross terms vanish by L4 and its transpose).
- L6 D Dᵀ is PSD (xᵀDDᵀx = ‖Dᵀx‖² ≥ 0).
- Main: C Cᵀ − C₀C₀ᵀ = D Dᵀ, PSD.
- L7 (optional) C₀C₀ᵀ = (XᵀX)⁻¹.

Phase 2 (optional): y = Xβ + ε, E ε = 0, ε coordinates uncorrelated with variance σ².
For each a: Var(aᵀCy) = σ² aᵀCCᵀa ≥ σ² aᵀ(XᵀX)⁻¹a = Var(aᵀC₀y).

---
# Phase 2 blueprint — probabilistic wrapper (source: Freedman, references/README.md)

Model: y = Xβ + ε on a probability space (Ω, μ). Errors ε_i: L², mean 0, cov(ε_i, ε_j) = σ² δ_ij.
Estimator of aᵀβ: aᵀ(Cy). (Scalar form: avoids a vector covariance matrix; Mathlib has scalar `cov[X,Y;μ]`, `Var[X;μ]`.)

- P1 `est_obs_eq`: aᵀ C (Xβ + ε) = aᵀCXβ + Σ_i (Cᵀa)_i ε_i  (dotProduct/mulVec algebra).
- P2 `integral_est`: E[aᵀCy] = aᵀCXβ (linearity of integral; E ε_i = 0; needs integrability from MemLp 2).
- P3 `variance_est`: Var[aᵀCy] = Var[Σ w_i ε_i] with w = Cᵀa (constant shift does not change variance)
  = Σ_i Σ_j w_i w_j cov(ε_i, ε_j) = σ² Σ w_i² = σ² aᵀ(CCᵀ)a.
  Mathlib helpers (grep-verified in Probability/Moments): `covariance_self`, `covariance_fun_sum_fun_sum`,
  `covariance_const_mul_left/right`, `variance_const_mul`. Still to find: variance of (const + Z) and
  Var = cov(Z,Z) rewriting, via `exact?`/grep.
- Main `gauss_markov_variance`: unbiasedness of C from hC (aᵀCXβ = aᵀβ); of OLS from `ols_unbiased`;
  Var(C) − Var(OLS) = σ² aᵀ(CCᵀ − C₀C₀ᵀ)a ≥ 0 from phase-1 `gauss_markov` (PosSemidef) and σ² ≥ 0.

Fidelity flags for phase 2 (user decides):
1. Errors modeled as `Fin n → Ω → ℝ` with pairwise `cov` (not a random vector); equal variance via `cov_eq` diagonal.
2. Conditioning on X is replaced by X being a fixed (deterministic) matrix, as in the paper.
3. `σ2 ≥ 0` is an explicit hypothesis (it follows from the diagonal when n > 0, but not when n = 0).
4. Statement is per linear combination aᵀβ (scalar variance); the matrix-valued covariance version is phase 1.
5. Uniqueness is not lifted to the probabilistic setting (would need Var(aᵀ·) = for all a ⇒ equal).
