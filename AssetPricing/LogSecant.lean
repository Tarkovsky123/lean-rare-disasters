/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic lower bound for the weighted logarithmic secant error

The secant passes through the two possible normalized kernel values of the
extremal economy. The lower bound is exact at both endpoints.
-/

public section

namespace AssetPricing.JointBound

/-- The tangent to the logarithm at a positive point is a global upper bound. -/
private theorem log_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log x - Real.log a ≤ a⁻¹ * (x - a) := by
  rw [← Real.log_div hx.ne' ha.ne', mul_sub, inv_mul_cancel₀ ha.ne', mul_comm a⁻¹ x,
    ← div_eq_mul_inv]
  exact Real.log_le_sub_one_of_pos (div_pos hx ha)

/-- Multiplying by the displacement from the left endpoint removes the sign
change of the secant error, including to the left of the interval. -/
private theorem log_secant_sign {a x D : ℝ} (ha : 0 < a) (haD : a < D)
    (hx : 0 < x) (hxD : x ≤ D) :
    0 ≤ (x - a) * (Real.log x - Real.log a -
      (Real.log D - Real.log a) / (D - a) * (x - a)) := by
  by_cases hxa : x = a
  · simp [hxa]
  have hs : (Real.log D - Real.log a) / (D - a) ≤ (Real.log x - Real.log a) / (x - a) := by
    rcases hxD.eq_or_lt with heq | hlt
    · subst x
      exact le_rfl
    · exact (strictConcaveOn_log_Ioi.secant_strict_mono ha hx (ha.trans haD)
        hxa haD.ne' hlt).le
  calc
    0 ≤ (x - a) ^ 2 * ((Real.log x - Real.log a) / (x - a) -
        (Real.log D - Real.log a) / (D - a)) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs)
    _ = _ := by
      rw [sq, mul_assoc, mul_sub (x - a) ((Real.log x - Real.log a) / (x - a)),
        mul_div_cancel₀ _ (sub_ne_zero.mpr hxa),
        mul_comm (x - a) ((Real.log D - Real.log a) / (D - a))]

/-- Some nonnegative multiple of the quadratic vanishing at `a` and `D` bounds
the weighted logarithmic secant error from below on the entire interval `(0,D]`. -/
theorem exists_log_minorant {D a : ℝ} (hD : 1 < D) (ha : 0 < a) (ha' : a < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ x : ℝ, 0 < x → x ≤ D →
      q * ((x - D) * (x - a)) ≤ (x - 1) *
        (Real.log x - Real.log a - ((Real.log D - Real.log a) / (D - a)) * (x - a)) := by
  let k := (Real.log D - Real.log a) / (D - a)
  let p := (1 - a) / (D - a)
  have haD := ha'.trans hD
  have hd := sub_pos.mpr haD
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr ha'.le) hd.le
  have hp' : p ≤ 1 := (div_le_one hd).mpr (sub_le_sub hD.le le_rfl)
  have hk : k ≤ a⁻¹ := (div_le_iff₀ hd).mpr (log_tangent ha (ha.trans haD))
  refine ⟨p * (a⁻¹ - k), mul_nonneg hp (sub_nonneg.mpr hk), ?_⟩
  intro x hx hxD
  let z := Real.log x - Real.log a - k * (x - a)
  have hz : z ≤ (a⁻¹ - k) * (x - a) := by
    rw [sub_mul]
    exact sub_le_sub (log_tangent ha hx) le_rfl
  have hsign : 0 ≤ (x - a) * z := log_secant_sign ha haD hx hxD
  have hmix : x - 1 = (1 - p) * (x - a) + p * (x - D) := by
    have hkey : p * (D - a) = 1 - a := div_mul_cancel₀ _ hd.ne'
    linarith only [hkey]
  change p * (a⁻¹ - k) * ((x - D) * (x - a)) ≤ (x - 1) * z
  calc
    _ = p * ((x - D) * ((a⁻¹ - k) * (x - a))) := by ring
    _ ≤ p * ((x - D) * z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left hz (sub_nonpos.mpr hxD)) hp
    _ ≤ (1 - p) * ((x - a) * z) + p * ((x - D) * z) :=
      le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp') hsign)
    _ = (x - 1) * z := by rw [hmix]; ring

end AssetPricing.JointBound
