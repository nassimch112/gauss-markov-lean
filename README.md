# Gauss–Markov theorem in Lean 4 + Mathlib

A formalization of the Gauss–Markov theorem (OLS is the best linear unbiased estimator, BLUE)
for a fixed design matrix, following D. A. Freedman, *Notes on the Gauss-Markov theorem* (2004).
See `references/README.md` for sources and a paper-step → Lean-lemma table.

Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lakefile.toml`). Status: **complete, no `sorry`**.

## What is proved

Notation: `X : Matrix (Fin n) (Fin p) ℝ`, `C : Matrix (Fin p) (Fin n) ℝ`,
`olsMap X = (Xᵀ X)⁻¹ Xᵀ`.

**Phase 1: matrix core** (`GaussMarkov/Basic.lean`)

```lean
theorem gauss_markov (hX : Function.Injective X.mulVec)
    (hC : ∀ β, C *ᵥ (X *ᵥ β) = β) :
    (C * Cᵀ - olsMap X * (olsMap X)ᵀ).PosSemidef

lemma ols_unbiased (hX : Function.Injective X.mulVec) :
    ∀ β, olsMap X *ᵥ (X *ᵥ β) = β

theorem gauss_markov_unique (hX ...) (hC ...) (heq : C * Cᵀ = olsMap X * (olsMap X)ᵀ) :
    C = olsMap X
```

**Phase 2: probabilistic form** (`GaussMarkov/Probabilistic.lean`)

Model `y = X β + ε` with `ErrorModel μ σ2 ε`: each `ε i` is in L², has mean 0, and
`cov[ε i, ε j; μ] = σ2` if `i = j`, else `0`. For a direction `a`:

```lean
theorem gauss_markov_variance (hε : ErrorModel μ σ2 ε) (hσ : 0 ≤ σ2) ... (a β) :
    μ[est C a (obs X β ε)] = a ⬝ᵥ β ∧
    μ[est (olsMap X) a (obs X β ε)] = a ⬝ᵥ β ∧
    Var[est (olsMap X) a (obs X β ε); μ] ≤ Var[est C a (obs X β ε); μ]
```

## Modeling choices (fidelity notes)

- Full column rank is stated as injectivity of `X.mulVec`; a bridge lemma gives invertibility of `Xᵀ X`.
- "Unbiased" is stated as `∀ β, C (X β) = β` (equivalent to `C X = 1`, lemma `unbiased_iff`).
- Phase 1 drops the factor `σ²` (it multiplies both sides).
- Phase 2 is per linear combination `aᵀβ` with scalar `Var`; it is equivalent to the matrix Loewner statement.
- `X` is fixed (no random design); estimators are linear (`C y`, no intercept); scalars are `ℝ`.
- Not formalized: uniqueness in the probabilistic setting, random design, affine estimators, general fields.

## Build

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

`#print axioms` at the end of `Basic.lean` and `Probabilistic.lean` shows the main theorems use only
`propext`, `Classical.choice`, `Quot.sound`.

## Files

- `GaussMarkov/Basic.lean`: phase 1.
- `GaussMarkov/Probabilistic.lean`: phase 2.
- `BLUEPRINT.md`: prose proof and phase 2 plan. `PROGRESS.md`: log of lemmas, decisions, dead ends.
- `references/README.md`: sources.

## AI assistance

The Lean code and drafts in this repository were written with substantial help from Claude (Anthropic).
The theorem statements and modeling choices were reviewed and approved by the repository owner, and every
proof is checked by Lean (no `sorry`; see the axiom checks above).

## License

Apache License 2.0 (see `LICENSE`), the same license as Mathlib. It covers the Lean code and the
documentation in this repository. Copyright (c) 2026 The GaussMarkov authors.
