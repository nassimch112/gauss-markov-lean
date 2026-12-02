/-
Copyright (c) 2026 The GaussMarkov authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussMarkov.Basic

set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
# Gauss–Markov, phase 2: the probabilistic wrapper (compiled, no sorries)

Model `y = X β + ε` with centered, square-integrable, pairwise uncorrelated errors of common
variance `σ2`. For a direction `a`, the scalar estimator `aᵀ (C y)` of `aᵀ β` has variance
`σ2 * aᵀ (C Cᵀ) a`, so phase 1 gives: OLS has minimal variance among linear unbiased estimators.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace GaussMarkov

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

/-- Error model: centered, square-integrable, uncorrelated, common variance `σ2`. -/
structure ErrorModel (μ : Measure Ω) (σ2 : ℝ) (ε : Fin n → Ω → ℝ) : Prop where
  memLp : ∀ i, MemLp (ε i) 2 μ
  mean_zero : ∀ i, μ[ε i] = 0
  cov_eq : ∀ i j, cov[ε i, ε j; μ] = if i = j then σ2 else 0

/-- Observations `y = X β + ε`. -/
def obs (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (ε : Fin n → Ω → ℝ) :
    Fin n → Ω → ℝ :=
  fun i ω => (X *ᵥ β) i + ε i ω

/-- The scalar estimator `aᵀ (C y)` of `aᵀ β`. -/
def est (C : Matrix (Fin p) (Fin n) ℝ) (a : Fin p → ℝ) (y : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => a ⬝ᵥ (C *ᵥ fun i => y i ω)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {σ2 : ℝ} {ε : Fin n → Ω → ℝ}

/-- Helper: `aᵀ (C e) = Σ_i (Cᵀ a)_i e_i`. -/
lemma dot_mulVec_eq (C : Matrix (Fin p) (Fin n) ℝ) (a : Fin p → ℝ) (e : Fin n → ℝ) :
    a ⬝ᵥ (C *ᵥ e) = ∑ i, (Cᵀ *ᵥ a) i * e i := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rfl

/-- P1: the estimator is a constant plus a weighted sum of the errors, with weights `Cᵀ a`. -/
lemma est_obs_eq (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (a β : Fin p → ℝ) :
    est C a (obs X β ε) = fun ω => a ⬝ᵥ (C *ᵥ (X *ᵥ β)) + ∑ i, (Cᵀ *ᵥ a) i * ε i ω := by
  funext ω
  have h : (fun i => (X *ᵥ β) i + ε i ω) = X *ᵥ β + fun i => ε i ω := rfl
  simp only [est, obs]
  rw [h, Matrix.mulVec_add, dotProduct_add, dot_mulVec_eq C a (fun i => ε i ω)]

/-- P2: expectation of the estimator is `aᵀ C X β`. -/
lemma integral_est (hε : ErrorModel μ σ2 ε) (X : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (a β : Fin p → ℝ) :
    μ[est C a (obs X β ε)] = a ⬝ᵥ (C *ᵥ (X *ᵥ β)) := by
  have hint : ∀ i, Integrable (ε i) μ := fun i => (hε.memLp i).integrable one_le_two
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω => (Cᵀ *ᵥ a) i * ε i ω) μ := fun i _ => (hint i).const_mul _
  rw [est_obs_eq]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hw), integral_finsetSum _ hw]
  simp [integral_const_mul, hε.mean_zero]

/-- P3: variance of the estimator is `σ2 * aᵀ (C Cᵀ) a`. -/
lemma variance_est (hε : ErrorModel μ σ2 ε) (X : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (a β : Fin p → ℝ) :
    Var[est C a (obs X β ε); μ] = σ2 * (a ⬝ᵥ ((C * Cᵀ) *ᵥ a)) := by
  have hw : ∀ i, MemLp (fun ω => (Cᵀ *ᵥ a) i * ε i ω) 2 μ :=
    fun i => (hε.memLp i).const_mul _
  have hZ : MemLp (fun ω => ∑ i, (Cᵀ *ᵥ a) i * ε i ω) 2 μ :=
    memLp_finsetSum _ (fun i _ => hw i)
  have hcov : ∀ i j, cov[fun ω => (Cᵀ *ᵥ a) i * ε i ω, fun ω => (Cᵀ *ᵥ a) j * ε j ω; μ]
      = (Cᵀ *ᵥ a) i * (Cᵀ *ᵥ a) j * (if i = j then σ2 else 0) := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right, hε.cov_eq, mul_assoc]
  have hq : a ⬝ᵥ ((C * Cᵀ) *ᵥ a) = ∑ i, (Cᵀ *ᵥ a) i * (Cᵀ *ᵥ a) i := by
    rw [← Matrix.mulVec_mulVec, dot_mulVec_eq]
  rw [est_obs_eq, variance_const_add hZ.aestronglyMeasurable,
    ← covariance_self hZ.aestronglyMeasurable.aemeasurable,
    covariance_fun_sum_fun_sum hw hw]
  simp_rw [hcov]
  rw [hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_ite, Finset.sum_ite_eq]; ring

/-- Gauss–Markov (probabilistic form, per linear combination `aᵀ β`): both `aᵀ C y` and the OLS
estimator are unbiased for `aᵀ β`, and OLS has the smaller variance. -/
theorem gauss_markov_variance (hε : ErrorModel μ σ2 ε) (hσ : 0 ≤ σ2)
    (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hX : Function.Injective X.mulVec)
    (hC : ∀ β : Fin p → ℝ, C *ᵥ (X *ᵥ β) = β) (a β : Fin p → ℝ) :
    μ[est C a (obs X β ε)] = a ⬝ᵥ β ∧
    μ[est (olsMap X) a (obs X β ε)] = a ⬝ᵥ β ∧
    Var[est (olsMap X) a (obs X β ε); μ] ≤ Var[est C a (obs X β ε); μ] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_est hε, hC β]
  · rw [integral_est hε, ols_unbiased X hX β]
  · rw [variance_est hε, variance_est hε]
    have hPSD := gauss_markov X C hX hC
    have h := hPSD.dotProduct_mulVec_nonneg a
    have h' : a ⬝ᵥ ((olsMap X * (olsMap X)ᵀ) *ᵥ a) ≤ a ⬝ᵥ ((C * Cᵀ) *ᵥ a) := by
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h
      exact h
    exact mul_le_mul_of_nonneg_left h' hσ

end GaussMarkov

#print axioms GaussMarkov.gauss_markov_variance
