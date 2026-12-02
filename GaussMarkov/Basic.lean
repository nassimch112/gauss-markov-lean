/-
Copyright (c) 2026 The GaussMarkov authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

set_option linter.style.header false

/-!
# Gauss–Markov theorem, matrix core (phase 1)

For `X : Matrix (Fin n) (Fin p) ℝ` with injective `X.mulVec` (full column rank) and any linear
unbiased estimator `C` (`C * X = 1`), `C * Cᵀ - C₀ * C₀ᵀ` is positive semidefinite, where
`C₀ = (Xᵀ X)⁻¹ Xᵀ` is the OLS map. Also: OLS is unbiased, and equality of covariance forces
`C = C₀`. The factor `σ²` is dropped (it multiplies both sides).
-/

open Matrix

namespace GaussMarkov

variable {n p : ℕ}

/-- OLS map `C₀ = (XᵀX)⁻¹ Xᵀ`. -/
noncomputable def olsMap (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (Xᵀ * X)⁻¹ * Xᵀ

/-- L0: full column rank (injective `X`) gives an invertible Gram matrix. -/
lemma isUnit_gram_of_injective (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : Function.Injective X.mulVec) : IsUnit (Xᵀ * X).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w h
  have h1 : (Xᵀ * X) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have h2 : (X *ᵥ (v - w)) ⬝ᵥ (X *ᵥ (v - w)) = 0 := by
    have h' : (v - w) ⬝ᵥ ((Xᵀ * X) *ᵥ (v - w)) = 0 := by rw [h1, dotProduct_zero]
    rwa [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h'
  have h3 : X *ᵥ (v - w) = 0 := dotProduct_self_eq_zero.1 h2
  have h4 : X.mulVec (v - w) = X.mulVec 0 := by rw [h3, Matrix.mulVec_zero]
  exact sub_eq_zero.1 (hX h4)

/-- L1: the OLS map is a left inverse of `X`. -/
lemma ols_mul (X : Matrix (Fin n) (Fin p) ℝ) (hG : IsUnit (Xᵀ * X).det) :
    olsMap X * X = 1 := by
  unfold olsMap
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ hG

/-- L2: unbiasedness for every `β` is equivalent to `C * X = 1`. -/
lemma unbiased_iff (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ β : Fin p → ℝ, C *ᵥ (X *ᵥ β) = β) ↔ C * X = 1 := by
  rw [Matrix.ext_iff_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.one_mulVec]

/-- L3: the difference `C - C₀` kills `X`. -/
lemma sub_mul_eq_zero (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hG : IsUnit (Xᵀ * X).det) (hC : C * X = 1) :
    (C - olsMap X) * X = 0 := by
  rw [Matrix.sub_mul, hC, ols_mul X hG, sub_self]

/-- L3b: transpose of the OLS map: `C₀ᵀ = X (XᵀX)⁻¹`. -/
lemma ols_transpose (X : Matrix (Fin n) (Fin p) ℝ) :
    (olsMap X)ᵀ = X * (Xᵀ * X)⁻¹ := by
  unfold olsMap
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- L4: `(C - C₀) C₀ᵀ = 0`. -/
lemma sub_mul_ols_transpose (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hG : IsUnit (Xᵀ * X).det) (hC : C * X = 1) :
    (C - olsMap X) * (olsMap X)ᵀ = 0 := by
  rw [ols_transpose, ← Matrix.mul_assoc, sub_mul_eq_zero X C hG hC, Matrix.zero_mul]

/-- L5: orthogonal decomposition of `C Cᵀ`. -/
lemma mul_transpose_decomp (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hG : IsUnit (Xᵀ * X).det) (hC : C * X = 1) :
    C * Cᵀ = olsMap X * (olsMap X)ᵀ + (C - olsMap X) * (C - olsMap X)ᵀ := by
  have h4 := sub_mul_ols_transpose X C hG hC
  have h4' : olsMap X * (C - olsMap X)ᵀ = 0 := by
    have := congrArg Matrix.transpose h4
    simpa [Matrix.transpose_mul] using this
  have key : ∀ A B : Matrix (Fin p) (Fin n) ℝ,
      (A + B) * (A + B)ᵀ = A * Aᵀ + A * Bᵀ + B * Aᵀ + B * Bᵀ := by
    intro A B
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  have hCD : C = olsMap X + (C - olsMap X) := by abel
  calc C * Cᵀ = (olsMap X + (C - olsMap X)) * (olsMap X + (C - olsMap X))ᵀ := by
        rw [← hCD]
    _ = olsMap X * (olsMap X)ᵀ + olsMap X * (C - olsMap X)ᵀ
          + (C - olsMap X) * (olsMap X)ᵀ + (C - olsMap X) * (C - olsMap X)ᵀ := key _ _
    _ = olsMap X * (olsMap X)ᵀ + (C - olsMap X) * (C - olsMap X)ᵀ := by
        rw [h4, h4']; simp

/-- L6: `D Dᵀ` is positive semidefinite. (Check whether Mathlib already has this.) -/
lemma posSemidef_mul_transpose_self (D : Matrix (Fin p) (Fin n) ℝ) :
    (D * Dᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose D

/-- L7 (optional): `C₀ C₀ᵀ = (XᵀX)⁻¹`. -/
lemma ols_mul_transpose (X : Matrix (Fin n) (Fin p) ℝ) (hG : IsUnit (Xᵀ * X).det) :
    olsMap X * (olsMap X)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [ols_transpose]
  unfold olsMap
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, Matrix.mul_nonsing_inv _ hG, Matrix.mul_one]

/-- L8: OLS itself is a linear unbiased estimator (so the bound in `gauss_markov` is attained). -/
lemma ols_unbiased (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : Function.Injective X.mulVec) :
    ∀ β : Fin p → ℝ, olsMap X *ᵥ (X *ᵥ β) = β := by
  intro β
  rw [Matrix.mulVec_mulVec, ols_mul X (isUnit_gram_of_injective X hX), Matrix.one_mulVec]

/-- Gauss–Markov, matrix core: OLS has minimal covariance (Loewner order) among linear
unbiased estimators. -/
theorem gauss_markov (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hX : Function.Injective X.mulVec)
    (hC : ∀ β : Fin p → ℝ, C *ᵥ (X *ᵥ β) = β) :
    (C * Cᵀ - olsMap X * (olsMap X)ᵀ).PosSemidef := by
  have hG := isUnit_gram_of_injective X hX
  have hCX := (unbiased_iff X C).1 hC
  have h5 := mul_transpose_decomp X C hG hCX
  have h6 := posSemidef_mul_transpose_self (C - olsMap X)
  rw [h5]
  simpa using h6

/-- Uniqueness: an unbiased `C` whose covariance matches OLS's equals OLS. -/
theorem gauss_markov_unique (X : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hX : Function.Injective X.mulVec)
    (hC : ∀ β : Fin p → ℝ, C *ᵥ (X *ᵥ β) = β)
    (heq : C * Cᵀ = olsMap X * (olsMap X)ᵀ) :
    C = olsMap X := by
  have hG := isUnit_gram_of_injective X hX
  have hCX := (unbiased_iff X C).1 hC
  have h5 := mul_transpose_decomp X C hG hCX
  rw [heq] at h5
  have h6 : olsMap X * (olsMap X)ᵀ + 0
      = olsMap X * (olsMap X)ᵀ + (C - olsMap X) * (C - olsMap X)ᵀ := by
    rw [add_zero]; exact h5
  have h0 : (C - olsMap X) * (C - olsMap X)ᵀ = 0 := (add_left_cancel h6).symm
  have h7 : C - olsMap X = 0 := by
    rw [← Matrix.self_mul_conjTranspose_eq_zero, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h0
  exact sub_eq_zero.1 h7

end GaussMarkov

#print axioms GaussMarkov.gauss_markov
#print axioms GaussMarkov.gauss_markov_unique
