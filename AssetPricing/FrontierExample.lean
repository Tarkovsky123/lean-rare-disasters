/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.JointBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A certified numerical interval for the joint bound

With a 50% consumption floor, a time discount factor and gross risk-free return
both equal to one, and relative risk aversion five, the cap is `D = 32`.
At 2% volatility of log consumption growth the target in the scalar equation
is `0.1`. All decimal bounds below are exact rationals.
-/

public section

namespace AssetPricing.JointBound

/-- Bound the logarithmic secant slope using `log 32 = 5 log 2` and the tangent
inequality for the logarithm applied at `x` and its reciprocal. -/
private theorem slope_bounds_32 {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (5 * 0.6931471803 - (x - 1)) / (32 - x) ≤ logSlope 32 x ∧
    logSlope 32 x ≤ (5 * 0.6931471808 - (1 - x⁻¹)) / (32 - x) := by
  have hlog : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  have hd : 0 ≤ 32 - x := sub_nonneg.mpr (hx.2.le.trans (by norm_num))
  rw [logSlope, hlog]
  constructor
  · exact div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num))
        (Real.log_le_sub_one_of_pos hx.1)) hd
  · exact div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num))
        (Real.one_sub_inv_le_log_of_pos hx.1)) hd

/-- Convert a proposed Sharpe ratio to the corresponding lower kernel value. -/
private theorem frontier_at_test {s : ℝ} (hs : 0 ≤ s) :
    frontier 32 (1 - s ^ 2 / 31) = s := by
  rw [frontier, show ((32 : ℝ) - 1) * (1 - (1 - s ^ 2 / 31)) = s ^ 2 by ring,
    Real.sqrt_sq hs]

/-- For `D = 32` and target `0.1`, the maximum Sharpe ratio lies strictly
between `0.8885` and `0.8887`. -/
theorem numerical_frontier {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (he : frontier 32 a * logSlope 32 a = 0.1) :
    0.8885 < frontier 32 a ∧ frontier 32 a < 0.8887 := by
  let x := 1 - (0.8885 : ℝ) ^ 2 / 31
  let y := 1 - (0.8887 : ℝ) ^ 2 / 31
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [x, Set.mem_Ioo]
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [y, Set.mem_Ioo]
  have hfx : frontier 32 x = 0.8885 := frontier_at_test (by norm_num)
  have hfy : frontier 32 y = 0.8887 := frontier_at_test (by norm_num)
  have hlow : frontier 32 x * logSlope 32 x < 0.1 := by
    rw [hfx]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (slope_bounds_32 hx).2 (by norm_num)) ?_
    norm_num [x]
  have hhigh : 0.1 < frontier 32 y * logSlope 32 y := by
    rw [hfy]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (slope_bounds_32 hy).1 (by norm_num))
    norm_num [y]
  have hanti := frontier_strictAnti (show (1 : ℝ) < 32 by norm_num)
  have hax : a < x := (hanti.lt_iff_gt hx ha).mp (hlow.trans_eq he.symm)
  have hya : y < a := (hanti.lt_iff_gt ha hy).mp (he.trans_lt hhigh)
  have hf : StrictAntiOn (frontier 32) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    exact Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr hv.2.le))
      (mul_lt_mul_of_pos_left (sub_lt_sub_left huv 1) (by norm_num))
  rw [← hfx, ← hfy]
  exact ⟨hf ha hx hax, hf hy ha hya⟩

/-- In the half-consumption example both a 2% cap and an exact 2% volatility
give the same attainable maximum, strictly between 0.8885 and 0.8887. -/
theorem half_consumption_maximum :
    ∃ s : ℝ, 0.8885 < s ∧ s < 0.8887 ∧
      IsGreatest (ratios 1 5 (-Real.log 2) 1 (Set.Iic 0.02)) s ∧
      IsGreatest (ratios 1 5 (-Real.log 2) 1 {0.02}) s := by
  have hd : (32 : ℝ) = 1 * ConsumptionFloor.cap 1 5 (-Real.log 2) := by
    rw [ConsumptionFloor.cap, neg_mul_neg, Real.exp_ofNat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  obtain ⟨a, ⟨ha, hr, hc, he⟩, _⟩ := sharp_joint_bound (ε := 0.02)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hd (by norm_num)
  have hs := numerical_frontier ha (hr.trans (by norm_num))
  exact ⟨frontier 32 a, hs.1, hs.2, hc, he⟩

end AssetPricing.JointBound
