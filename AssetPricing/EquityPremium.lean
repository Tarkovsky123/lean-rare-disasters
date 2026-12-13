/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.Lognormal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The equity premium puzzle

The observed absolute Sharpe ratio supplies a lower bound on the coefficient of
variation of any pricing kernel. For Gaussian log consumption growth it therefore
bounds the absolute CRRA coefficient from below.
-/

public section

open MeasureTheory ProbabilityTheory

namespace AssetPricing

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The L² inner product of two centered payoffs is their covariance. -/
private theorem inner_centered_eq_covariance [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    inner ℝ ((hX.sub (memLp_const P[X])).toLp _) ((hY.sub (memLp_const P[Y])).toLp _) =
      covariance X Y P := by
  rw [L2.inner_def, covariance]
  apply integral_congr_ae
  filter_upwards [(hX.sub (memLp_const P[X])).coeFn_toLp,
    (hY.sub (memLp_const P[Y])).coeFn_toLp] with ω hx hy
  rw [Real.inner_apply, hx, hy]
  rfl

variable {X R : Ω → ℝ} {μ σ β γ Rf S : ℝ}

/-- Invert the volatility formula without imposing a sign on risk aversion. -/
theorem gamma_lower_bound_of_vol (hσ : 0 < σ) (hS : 0 < S)
    (hvol : S ≤ Real.sqrt (Real.exp (γ ^ 2 * σ ^ 2) - 1)) :
    Real.sqrt (Real.log (1 + S ^ 2)) / σ ≤ |γ| := by
  have hpos := Real.one_le_exp (mul_nonneg (sq_nonneg γ) (sq_nonneg σ))
  rw [div_le_iff₀ hσ, Real.sqrt_le_left (mul_nonneg (abs_nonneg γ) hσ.le), mul_pow,
    sq_abs, Real.log_le_iff_le_exp (add_pos_of_pos_of_nonneg one_pos (sq_nonneg S))]
  exact le_sub_iff_add_le'.mp ((Real.le_sqrt hS.le (sub_nonneg.mpr hpos)).mp hvol)

/-- A positive lower bound on a priced return's absolute Sharpe ratio constrains CRRA. -/
theorem gamma_lower_bound
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hσ : 0 < σ) (hβ : 0 < β)
    (hprice : (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1)
    (hf : (∫ ω, crraSDF β γ X ω ∂P) * Rf = 1)
    (hS : 0 < S) (hSharpe : S ≤ |P[R] - Rf| / Real.sqrt (variance R P)) :
    Real.sqrt (Real.log (1 + S ^ 2)) / σ ≤ |γ| := by
  have : IsProbabilityMeasure P :=
    hX.isProbabilityMeasure_iff.mpr (instIsProbabilityMeasureGaussianReal μ _)
  have hm := memLp_crraSDF hX β γ
  -- The discounted payoff has nonzero integral, and the SDF is strictly positive.
  have hprod : Integrable (crraSDF β γ X * R) P :=
    Integrable.of_integral_ne_zero (ne_zero_of_eq_one hprice)
  have hmeas : AEMeasurable R P := by
    have heq : crraSDF β γ X * R / crraSDF β γ X = R := by
      funext ω
      exact mul_div_cancel_left₀ _ (mul_pos hβ (Real.exp_pos _)).ne'
    exact heq ▸ hprod.aemeasurable.div hm.aemeasurable
  -- A positive Sharpe ratio rules out both zero variance and an infinite second moment.
  have hvol : 0 < Real.sqrt (variance R P) := by
    by_contra! h
    rw [le_antisymm h (Real.sqrt_nonneg _), div_zero] at hSharpe
    exact hS.not_ge hSharpe
  have hR := memLp_two_of_variance_ne_zero hmeas.aestronglyMeasurable
    (Real.sqrt_pos.mp hvol).ne'
  apply gamma_lower_bound_of_vol hσ hS
  rw [← lognormal_sdf_vol_ratio hX hβ γ]
  -- Use the two centered L² vectors for this specific CRRA kernel and return.
  let m := crraSDF β γ X
  have hmean := integral_crraSDF_pos hX hβ γ
  change 0 < P[m] at hmean
  change P[m * R] = 1 at hprice
  change P[m] * Rf = 1 at hf
  refine hSharpe.trans ?_
  change |P[R] - Rf| / Real.sqrt (variance R P) ≤ Real.sqrt (variance m P) / P[m]
  rw [div_le_div_iff₀ hvol hmean, mul_comm, ← abs_of_pos hmean, ← abs_mul, mul_sub, hf,
    abs_sub_comm, ← hprice, ← covariance_eq_sub hm hR, ← inner_centered_eq_covariance hm hR]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    inner_centered_eq_covariance hm hm, inner_centered_eq_covariance hR hR,
    covariance_self hm.aemeasurable, covariance_self hR.aemeasurable]

/-- A rational certificate for the strict threshold, using a fourth power below 1.16. -/
theorem nineteen_lt_gamma_bound (hσ : 0 < σ) (hσ' : σ ≤ 0.02) (hS : 0.4 ≤ S) :
    19 < Real.sqrt (Real.log (1 + S ^ 2)) / σ := by
  rw [lt_div_iff₀ hσ, Real.lt_sqrt (by positivity)]
  have hbase : (55 / 53 : ℝ) ^ 4 ≤ 1 + S ^ 2 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.4) hS 2
    linarith
  calc
    (19 * σ) ^ 2 ≤ (19 * (0.02 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hσ' (by norm_num)) _
    _ < 4 * (1 - (55 / 53 : ℝ)⁻¹) := by norm_num
    _ ≤ 4 * Real.log (55 / 53) :=
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by norm_num)) (by norm_num)
    _ = Real.log ((55 / 53 : ℝ) ^ 4) := by
      rw [Real.log_pow]
      norm_num
    _ ≤ Real.log (1 + S ^ 2) := Real.log_le_log (by norm_num) hbase

/-- With at most 2% consumption volatility and an absolute Sharpe ratio of at least 0.4,
the magnitude of the CRRA coefficient must exceed 19. -/
theorem equity_premium_puzzle
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hσ : 0 < σ) (hσ' : σ ≤ 0.02) (hβ : 0 < β)
    (hprice : (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1)
    (hf : (∫ ω, crraSDF β γ X ω ∂P) * Rf = 1)
    (hSharpe : 0.4 ≤ |P[R] - Rf| / Real.sqrt (variance R P)) :
    19 < |γ| :=
  (nineteen_lt_gamma_bound hσ hσ' (le_refl 0.4)).trans_le
    (gamma_lower_bound hX hσ hβ hprice hf (by norm_num) hSharpe)

end AssetPricing
