/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.HansenJagannathan
public import AssetPricing.PowerKernel
import Mathlib.Tactic.Ring

/-!
# Martin's lower bound on the equity premium

In a finite economy, the risk-neutral variance of a priced gross return gives
a lower bound on its premium after discounting, provided the discounted return
has nonpositive covariance with the return. The identity behind this bound
also holds for signed state prices.
-/

@[expose] public section

noncomputable section

namespace AssetPricing.FiniteEconomy

variable {Ω : Type*} [Fintype Ω] (e : FiniteEconomy Ω) {R : Ω → ℝ} {Rf : ℝ}

/-- The state price multiplied by the gross risk-free return. -/
def rnWeight (Rf : ℝ) (i : Ω) : ℝ := e.p i * e.m i * Rf

/-- Risk-neutral variance of a priced return, centered at the risk-free return. -/
def rnVariance (R : Ω → ℝ) (Rf : ℝ) : ℝ :=
  ∑ i, e.rnWeight Rf i * (R i - Rf) ^ 2

/-- Nonnegative state prices and a nonnegative gross rate give nonnegative weights. -/
theorem rnWeight_nonneg (hm : ∀ i, 0 ≤ e.m i) (hRf : 0 ≤ Rf) (i : Ω) :
    0 ≤ e.rnWeight Rf i :=
  mul_nonneg (mul_nonneg (e.p_pos i).le (hm i)) hRf

/-- Pricing the risk-free asset normalizes the risk-neutral weights. -/
theorem sum_rnWeight (hf : e.IsRiskFree Rf) : ∑ i, e.rnWeight Rf i = 1 := by
  unfold rnWeight
  rw [← Finset.sum_mul]
  exact hf

/-- A payoff's risk-neutral mean equals its price compounded at the risk-free rate. -/
theorem sum_rnWeight_mul (X : Ω → ℝ) (Rf : ℝ) :
    ∑ i, e.rnWeight Rf i * X i = e.E (fun i ↦ e.m i * X i) * Rf := by
  unfold rnWeight E
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, mul_assoc (e.p i)]

/-- A priced gross return has risk-neutral mean equal to the gross risk-free rate. -/
theorem rnWeight_return (hR : e.IsPriced R) (Rf : ℝ) :
    ∑ i, e.rnWeight Rf i * R i = Rf := by
  unfold IsPriced at hR
  rw [e.sum_rnWeight_mul, hR, one_mul]

/-- Risk-neutral variance is nonnegative when all the weights are nonnegative. -/
theorem rnVariance_nonneg (R : Ω → ℝ) (hm : ∀ i, 0 ≤ e.m i) (hRf : 0 ≤ Rf) :
    0 ≤ e.rnVariance R Rf :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (e.rnWeight_nonneg hm hRf i) (sq_nonneg _)

/-- Discounting risk-neutral variance gives the price of the squared excess return. -/
theorem rnVariance_div (R : Ω → ℝ) (hRf : 0 < Rf) :
    e.rnVariance R Rf / Rf = e.E (fun i ↦ e.m i * (R i - Rf) ^ 2) := by
  unfold rnVariance
  rw [e.sum_rnWeight_mul (fun i ↦ (R i - Rf) ^ 2), mul_div_cancel_right₀ _ hRf.ne']

/-- Martin's identity decomposes the premium into discounted risk-neutral variance
and a correction for the covariance between the discounted and undiscounted returns. -/
theorem martin_identity (hR : e.IsPriced R) (hf : e.IsRiskFree Rf) (hRf : 0 < Rf) :
    e.E R - Rf = e.rnVariance R Rf / Rf - e.cov (fun i ↦ e.m i * R i) R := by
  unfold IsPriced at hR
  unfold IsRiskFree at hf
  have hsq : (fun i ↦ e.m i * (R i - Rf) ^ 2) =
      fun i ↦ e.m i * R i * R i - (e.m i * R i * 2 - e.m i * Rf) * Rf := by
    funext i
    ring
  rw [e.rnVariance_div R hRf, hsq, e.E_sub, e.E_mul_const, e.E_sub, e.E_mul_const,
    e.E_mul_const, cov, hR, hf]
  ring

/-- Under the negative correlation condition, discounted risk-neutral variance
is a lower bound on the expected excess return. -/
theorem martin_lower_bound (hR : e.IsPriced R) (hf : e.IsRiskFree Rf) (hRf : 0 < Rf)
    (hNCC : e.cov (fun i ↦ e.m i * R i) R ≤ 0) :
    e.rnVariance R Rf / Rf ≤ e.E R - Rf := by
  rw [e.martin_identity hR hf hRf]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right hNCC)

/-- The premium lies between Martin's lower bound and the Hansen–Jagannathan upper bound. -/
theorem martin_hj_bounds (hR : e.IsPriced R) (hf : e.IsRiskFree Rf) (hRf : 0 < Rf)
    (hNCC : e.cov (fun i ↦ e.m i * R i) R ≤ 0) :
    e.rnVariance R Rf / Rf ≤ e.E R - Rf ∧
      e.E R - Rf ≤ Rf * e.stdDev e.m * e.stdDev R :=
  ⟨e.martin_lower_bound hR hf hRf hNCC, (le_abs_self _).trans (e.hj_bound hR hf hRf)⟩

/-- A power kernel in the gross return gives Martin's bound without a separate sign assumption. -/
theorem martin_bound_of_power {a γ : ℝ} (hR : e.IsPriced R) (hf : e.IsRiskFree Rf)
    (hRf : 0 < Rf) (hpos : ∀ i, 0 < R i) (ha : 0 < a) (hγ : 1 ≤ γ)
    (hm : ∀ i, e.m i = a * R i ^ (-γ)) :
    e.rnVariance R Rf / Rf ≤ e.E R - Rf :=
  e.martin_lower_bound hR hf hRf (e.cov_mul_return_nonpos_of_power hpos ha hγ hm)

/-- The lower bound is exact for a kernel inversely proportional to the gross return. -/
theorem martin_eq_of_log {a : ℝ} (hR : e.IsPriced R) (hf : e.IsRiskFree Rf)
    (hRf : 0 < Rf) (hpos : ∀ i, 0 < R i) (hm : ∀ i, e.m i = a / R i) :
    e.E R - Rf = e.rnVariance R Rf / Rf := by
  rw [e.martin_identity hR hf hRf, e.cov_mul_return_eq_zero_of_log hpos hm, sub_zero]

end AssetPricing.FiniteEconomy
