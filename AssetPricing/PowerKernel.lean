/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.RiskPremium
public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Martin's negative correlation condition for a power pricing kernel

The power specification here concerns the gross return itself. Applying it to
the consumption model requires a link between consumption growth and that return.
-/

public section

namespace AssetPricing.FiniteEconomy

variable {Ω : Type*} [Fintype Ω] (e : FiniteEconomy Ω) {R : Ω → ℝ} {a γ : ℝ}

/-- Payoffs that move in opposite directions have nonpositive covariance under any state weights. -/
theorem cov_nonpos_of_antivary {X Y : Ω → ℝ} (h : Antivary X Y) : e.cov X Y ≤ 0 := by
  -- Average the rearrangement inequality over two independent draws of the state.
  have hpair :
      e.E (fun i ↦ e.E (fun j ↦ X i * Y i + X j * Y j)) ≤
      e.E (fun i ↦ e.E (fun j ↦ X i * Y j + X j * Y i)) := by
    unfold E
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (e.p_pos i).le
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (h.mul_add_mul_le_mul_add_mul i j) (e.p_pos j).le
  simp only [E_add, E_const, E_const_mul, E_mul_const, ← two_mul] at hpair
  exact sub_nonpos.mpr ((mul_le_mul_iff_right₀ zero_lt_two).mp hpair)

/-- For a power kernel with exponent `-γ` and `γ ≥ 1`, the discounted return decreases
weakly as the gross return rises, so Martin's covariance condition holds. -/
theorem cov_mul_return_nonpos_of_power (hR : ∀ i, 0 < R i) (ha : 0 < a) (hγ : 1 ≤ γ)
    (hm : ∀ i, e.m i = a * R i ^ (-γ)) :
    e.cov (fun i ↦ e.m i * R i) R ≤ 0 := by
  have hpow (i : Ω) : e.m i * R i = a * R i ^ (1 - γ) := by
    rw [hm i, mul_assoc, sub_eq_neg_add, Real.rpow_add_one (hR i).ne']
  apply e.cov_nonpos_of_antivary
  intro i j hij
  change e.m j * R j ≤ e.m i * R i
  rw [hpow j, hpow i]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (hR i) hij.le (sub_nonpos.mpr hγ)) ha.le

/-- In the log case the discounted return is constant, so its covariance with the return is zero. -/
theorem cov_mul_return_eq_zero_of_log (hR : ∀ i, 0 < R i) (hm : ∀ i, e.m i = a / R i) :
    e.cov (fun i ↦ e.m i * R i) R = 0 := by
  have hconst : (fun i ↦ e.m i * R i) = fun _ ↦ a := by
    funext i
    rw [hm i, div_mul_cancel₀ _ (hR i).ne']
  rw [hconst, cov, E_const_mul, E_const, sub_self]

end AssetPricing.FiniteEconomy
