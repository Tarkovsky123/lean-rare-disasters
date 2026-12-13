/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Volatility of the lognormal stochastic discount factor

The Gaussian moment-generating function at `-γ` and `-(2 * γ)` determines both
moments of the SDF. The discount factor and mean growth cancel in its coefficient
of variation. The calculation includes the zero-variance Gaussian law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace AssetPricing

variable {Ω : Type*}

/-- The CRRA stochastic discount factor as a function of log consumption growth. -/
def crraSDF (β γ : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ := β * Real.exp (-γ * X ω)

/-- Squaring the discount factor squares the discount parameter and doubles risk aversion. -/
theorem crraSDF_sq (β γ : ℝ) (X : Ω → ℝ) :
    crraSDF β γ X ^ 2 = crraSDF (β ^ 2) (2 * γ) X := by
  funext ω
  have h : -(2 * γ) * X ω = -γ * X ω + -γ * X ω := by ring
  rw [Pi.pow_apply, crraSDF, crraSDF, mul_pow, h, Real.exp_add, sq (Real.exp _)]

variable [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {μ σ : ℝ}
  (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)

include hX

/-- Exponential moments of Gaussian log consumption growth, for every real argument. -/
private theorem gaussian_mgf (t : ℝ) :
    (∫ ω, Real.exp (t * X ω) ∂P) = Real.exp (t * μ + t ^ 2 * σ ^ 2 / 2) := by
  change mgf X P t = _
  rw [mgf_gaussianReal hX]
  change Real.exp (μ * t + σ ^ 2 * t ^ 2 / 2) = _
  rw [mul_comm μ t, mul_comm (σ ^ 2)]

/-- The Gaussian law guarantees square integrability of the SDF. -/
theorem memLp_crraSDF (β γ : ℝ) : MemLp (crraSDF β γ X) 2 P := by
  have hint (b g : ℝ) : Integrable (crraSDF b g X) P :=
    (hX.integrable_comp (integrable_exp_mul_gaussianReal (-g))).const_mul b
  rw [memLp_two_iff_integrable_sq (hint β γ).aestronglyMeasurable]
  change Integrable (crraSDF β γ X ^ 2) P
  rw [crraSDF_sq]
  exact hint _ _

/-- Mean discount factor from the Gaussian moment-generating function at `-γ`. -/
theorem integral_crraSDF (β γ : ℝ) :
    (∫ ω, crraSDF β γ X ω ∂P) = β * Real.exp (-γ * μ + γ ^ 2 * σ ^ 2 / 2) := by
  unfold crraSDF
  rw [integral_const_mul, gaussian_mgf hX, neg_sq]

/-- A positive discount parameter gives a strictly positive mean SDF. -/
theorem integral_crraSDF_pos {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    0 < ∫ ω, crraSDF β γ X ω ∂P := by
  rw [integral_crraSDF hX]
  exact mul_pos hβ (Real.exp_pos _)

/-- The second moment factors into the squared mean and a volatility multiplier. -/
theorem integral_sq_crraSDF (β γ : ℝ) :
    (∫ ω, (crraSDF β γ X ^ 2) ω ∂P) =
      (∫ ω, crraSDF β γ X ω ∂P) ^ 2 * Real.exp (γ ^ 2 * σ ^ 2) := by
  rw [crraSDF_sq, integral_crraSDF hX, integral_crraSDF hX,
    mul_pow β (Real.exp _) 2, mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- The SDF's standard deviation relative to its mean depends only on `γ ^ 2 * σ ^ 2`. -/
theorem lognormal_sdf_vol_ratio {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    Real.sqrt (variance (crraSDF β γ X) P) / (∫ ω, crraSDF β γ X ω ∂P) =
      Real.sqrt (Real.exp (γ ^ 2 * σ ^ 2) - 1) := by
  have : IsProbabilityMeasure P :=
    hX.isProbabilityMeasure_iff.mpr (instIsProbabilityMeasureGaussianReal μ _)
  have hm := integral_crraSDF_pos hX hβ γ
  rw [variance_eq_sub (memLp_crraSDF hX β γ), integral_sq_crraSDF hX,
    ← mul_sub_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le, mul_div_cancel_left₀ _ hm.ne']

end AssetPricing
