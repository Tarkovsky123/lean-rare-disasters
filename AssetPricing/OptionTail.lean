/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.SVIX

/-!
# Truncation of the option strip

The squared shortfall below the lowest strike and squared excess above the
highest strike have finite prices under the moment assumptions for SVIX.
A finite discounted third moment gives a bound that vanishes as the strike
range expands to the entire nonnegative half-line.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.Martin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Price of the squared shortfall below `L` and the squared excess above `U`. -/
def tailPrice (P : Measure Ω) (m R : Ω → ℝ) (L U : ℝ) : ℝ :=
  ∫ ω, m ω * (max (L - R ω) 0 ^ 2 + max (R ω - U) 0 ^ 2) ∂P

/-- Subtracting a nonnegative amount and flooring at zero cannot raise a nonnegative square. -/
private theorem pos_part_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max (x - y) 0 ^ 2 ≤ x ^ 2 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hy) hx) 2

/-- The squared call payoff is at most the cubed return divided by its strike. -/
private theorem call_sq_le_cube_div {r U : ℝ} (hr : 0 ≤ r) (hU : 0 < U) :
    max (r - U) 0 ^ 2 ≤ r ^ 3 / U := by
  rcases le_total r U with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg (pow_nonneg hr _) hU.le
  · rw [le_div_iff₀ hU, pow_succ r 2]
    exact mul_le_mul (pos_part_sq_le hr hU.le) h hU.le (sq_nonneg _)

variable {P : Measure Ω} {m R : Ω → ℝ} {Rf : ℝ}

/-- The bond price and the discounted second moment suffice for tail integrability. -/
theorem tail_integrable (M : PricedMarket P m R Rf) {L U : ℝ} (hL : 0 ≤ L) (hU : 0 < U) :
    Integrable (fun ω ↦ m ω * (max (L - R ω) 0 ^ 2 + max (R ω - U) 0 ^ 2)) P := by
  have hm : Integrable m P := Integrable.of_integral_ne_zero (left_ne_zero_of_mul_eq_one M.bond)
  have hd : Integrable (fun ω ↦ m ω * L ^ 2 + m ω * R ω ^ 2) P :=
    (hm.mul_const _).add M.second
  apply hd.mono_nonneg
  · have hp : Measurable (fun ω ↦ max (L - R ω) 0) :=
      (measurable_const.sub M.measurable_return).max measurable_const
    have hc : Measurable (fun ω ↦ max (R ω - U) 0) :=
      (M.measurable_return.sub measurable_const).max measurable_const
    exact (M.measurable_kernel.mul ((hp.pow_const 2).add (hc.pow_const 2))).aestronglyMeasurable
  · exact M.kernel_nonneg.mono fun _ hx ↦
      mul_nonneg hx (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · filter_upwards [M.kernel_nonneg, M.return_nonneg] with ω hx hr
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (pos_part_sq_le hL hr)
      (pos_part_sq_le hr hU.le)) hx

/-- The bond bounds the lower tail, and the discounted third moment controls the upper tail. -/
theorem tail_le (M : PricedMarket P m R Rf) {L U : ℝ} (hL : 0 ≤ L) (hU : 0 < U)
    (h3 : Integrable (fun ω ↦ m ω * R ω ^ 3) P) :
    tailPrice P m R L U ≤ L ^ 2 / Rf + (∫ ω, m ω * R ω ^ 3 ∂P) / U := by
  have hm : Integrable m P := Integrable.of_integral_ne_zero (left_ne_zero_of_mul_eq_one M.bond)
  have hd : Integrable (fun ω ↦ m ω * L ^ 2 + m ω * R ω ^ 3 / U) P :=
    (hm.mul_const _).add (h3.div_const U)
  calc
    _ ≤ ∫ ω, m ω * L ^ 2 + m ω * R ω ^ 3 / U ∂P := by
      refine integral_mono_ae (tail_integrable M hL hU) hd ?_
      filter_upwards [M.kernel_nonneg, M.return_nonneg] with ω hx hr
      rw [mul_div_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (pos_part_sq_le hL hr)
        (call_sq_le_cube_div hr hU)) hx
    _ = _ := by
      have hb : P[m] * L ^ 2 = L ^ 2 / Rf := by
        rw [eq_div_iff M.rate_pos.ne', mul_right_comm, M.bond, one_mul]
      rw [integral_add (hm.mul_const _) (h3.div_const U), integral_mul_const, integral_div, hb]

/-- If the strike interval covers the return almost surely, no tail price is lost. -/
theorem tail_eq_zero (_M : PricedMarket P m R Rf) {L U : ℝ}
    (h : ∀ᵐ ω ∂P, L ≤ R ω ∧ R ω ≤ U) : tailPrice P m R L U = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with ω hω
  simp [max_eq_right (sub_nonpos.mpr hω.1), max_eq_right (sub_nonpos.mpr hω.2)]

end AssetPricing.Martin
