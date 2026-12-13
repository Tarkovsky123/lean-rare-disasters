/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.RiskPremium
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Hansen–Jagannathan bound in a finite economy

The covariance and premium bounds allow zero variance.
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
