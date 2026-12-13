/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.RiskPremium
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Hansen–Jagannathan bound in finite and general probability spaces

The covariance and premium bounds allow zero variance. Only the Sharpe ratio
requires division by the standard deviation of the return.
-/

public section

namespace AssetPricing.FiniteEconomy

variable {Ω : Type*} [Fintype Ω] (e : FiniteEconomy Ω)

/-- Weighted Cauchy–Schwarz bounds absolute covariance by the product of standard deviations. -/
theorem abs_cov_le (X Y : Ω → ℝ) :
    |e.cov X Y| ≤ e.stdDev X * e.stdDev Y := by
  unfold stdDev
  rw [← Real.sqrt_mul (e.variance_nonneg X)]
  apply Real.abs_le_sqrt
  rw [cov_eq_centered, variance_eq_centered_sq, variance_eq_centered_sq]
  unfold E
  -- Each weighted cross product squares to the product of the two weighted squares.
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ ?_ ?_ ?_
  · exact fun ω _ ↦ mul_nonneg (e.p_pos ω).le (sq_nonneg _)
  · exact fun ω _ ↦ mul_nonneg (e.p_pos ω).le (sq_nonneg _)
  · intro ω _
    apply le_of_eq
    rw [mul_pow, mul_pow, sq (e.p ω), mul_mul_mul_comm]

variable {R : Ω → ℝ} {Rf : ℝ}

/-- The Hansen–Jagannathan bound on the absolute risk premium of a priced return. -/
theorem hj_bound (hR : e.IsPriced R) (hf : e.IsRiskFree Rf) (hRf : 0 < Rf) :
    |e.E R - Rf| ≤ Rf * e.stdDev e.m * e.stdDev R := by
  rw [e.risk_premium hR hf, abs_mul, abs_neg, abs_of_pos hRf, mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.abs_cov_le e.m R) hRf.le

end AssetPricing.FiniteEconomy

/-! ## General probability spaces

The centered payoffs are elements of real L². Their inner product gives the covariance.
-/

namespace AssetPricing

open MeasureTheory ProbabilityTheory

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

/-- Cauchy–Schwarz for centered square-integrable payoffs on a finite measure space. -/
theorem abs_cov_le [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |covariance X Y P| ≤ Real.sqrt (variance X P) * Real.sqrt (variance Y P) := by
  rw [← inner_centered_eq_covariance hX hY]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    inner_centered_eq_covariance hX hX, inner_centered_eq_covariance hY hY,
    covariance_self hX.aemeasurable, covariance_self hY.aemeasurable]

/-- The absolute Sharpe ratio is bounded by the SDF's coefficient of variation. -/
theorem sharpe_le_sdf_vol [IsProbabilityMeasure P] {m R : Ω → ℝ} {Rf : ℝ}
    (hm : MemLp m 2 P) (hR : MemLp R 2 P) (hprice : (∫ ω, m ω * R ω ∂P) = 1)
    (hf : P[m] * Rf = 1) (hm_pos : 0 < P[m]) (hσ : 0 < Real.sqrt (variance R P)) :
    |P[R] - Rf| / Real.sqrt (variance R P) ≤ Real.sqrt (variance m P) / P[m] := by
  change P[m * R] = 1 at hprice
  rw [div_le_div_iff₀ hσ hm_pos, mul_comm, ← abs_of_pos hm_pos, ← abs_mul, mul_sub, hf,
    abs_sub_comm, ← hprice, ← covariance_eq_sub hm hR]
  exact abs_cov_le hm hR

end AssetPricing
