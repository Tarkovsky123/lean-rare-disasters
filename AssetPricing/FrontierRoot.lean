/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The scalar equation for the joint bound

For `D > 1`, the product of the frontier and the logarithmic secant slope
decreases strictly from infinity to zero as the lower endpoint runs from zero
to one. Every positive target therefore determines a unique lower endpoint.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace AssetPricing.JointBound

/-- Standard deviation of a mean-one variable supported on the two points `a` and `D`. -/
def frontier (D a : ℝ) : ℝ := Real.sqrt ((D - 1) * (1 - a))

/-- Slope of the secant line through the logarithm at `a` and `D`. -/
def logSlope (D a : ℝ) : ℝ := (Real.log D - Real.log a) / (D - a)

variable {D a w : ℝ}

/-- The logarithmic secant slope is positive on the admissible interval. -/
theorem logSlope_pos (hD : 1 < D) (ha : 0 < a) (ha' : a < 1) : 0 < logSlope D a :=
  div_pos (sub_pos.mpr (Real.log_lt_log ha (ha'.trans hD))) (sub_pos.mpr (ha'.trans hD))

/-- The frontier is positive when the two endpoints straddle one. -/
theorem frontier_pos (hD : 1 < D) (ha' : a < 1) : 0 < frontier D a :=
  Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hD) (sub_pos.mpr ha'))

/-- The frontier times the logarithmic secant slope decreases strictly on the unit interval. -/
theorem frontier_strictAnti (hD : 1 < D) :
    StrictAntiOn (fun a ↦ frontier D a * logSlope D a) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hflip (z : ℝ) : logSlope D z = (Real.log z - Real.log D) / (z - D) := by
    rw [logSlope, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hs : logSlope D y < logSlope D x := by
    rw [hflip, hflip]
    exact strictConcaveOn_log_Ioi.secant_strict_mono (zero_lt_one.trans hD)
      hx.1 hy.1 (hx.2.trans hD).ne (hy.2.trans hD).ne hxy
  have hf : frontier D y ≤ frontier D x :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy.le _) (sub_pos.mpr hD).le)
  exact (mul_lt_mul_of_pos_left hs (frontier_pos hD hy.2)).trans_le
    (mul_le_mul_of_nonneg_right hf (logSlope_pos hD hx.1 hx.2).le)

/-- Both factors are continuous up to and including the right endpoint. -/
private theorem product_continuousAt (hD : 1 < D) (ha : 0 < a) (ha' : a ≤ 1) :
    ContinuousAt (fun x ↦ frontier D x * logSlope D x) a := by
  unfold frontier logSlope
  exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).sqrt.mul
    ((continuousAt_const.sub (Real.continuousAt_log ha.ne')).div
      (continuousAt_const.sub continuousAt_id) (sub_pos.mpr (ha'.trans_lt hD)).ne')

/-- At zero only the logarithmic numerator diverges. Both other factors stay positive. -/
private theorem product_tendsto_atTop (hD : 1 < D) :
    Tendsto (fun x ↦ frontier D x * logSlope D x) (𝓝[>] 0) atTop := by
  have hD₀ := zero_lt_one.trans hD
  have hf : ContinuousAt (frontier D) 0 :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).sqrt
  have hi : ContinuousAt (fun x ↦ (D - x)⁻¹) 0 :=
    (continuousAt_const.sub continuousAt_id).inv₀ (sub_pos.mpr hD₀).ne'
  have hn : Tendsto (fun x ↦ Real.log D - Real.log x) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (Real.log D - b)] with x hx
    exact le_sub_comm.mp hx
  have hl : Tendsto (fun x ↦ logSlope D x) (𝓝[>] 0) atTop := by
    simp only [logSlope, div_eq_mul_inv]
    exact hn.atTop_mul_pos (inv_pos.mpr (sub_pos.mpr hD₀)) hi.continuousWithinAt
  exact Tendsto.pos_mul_atTop (frontier_pos hD zero_lt_one) hf.continuousWithinAt hl

/-- Every positive target selects exactly one lower endpoint in the open unit interval. -/
theorem existsUnique_root (hD : 1 < D) (hw : 0 < w) :
    ∃! a : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ frontier D a * logSlope D a = w := by
  let f := fun x ↦ frontier D x * logSlope D x
  have hc : ContinuousOn f (Ioo 0 1) := fun _ hx ↦
    (product_continuousAt hD hx.1 hx.2.le).continuousWithinAt
  have h₁ : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    have h : ContinuousWithinAt f (Iio 1) 1 :=
      (product_continuousAt hD zero_lt_one le_rfl).continuousWithinAt
    simpa [ContinuousWithinAt, f, frontier] using h
  have h₀ := product_tendsto_atTop hD
  obtain ⟨a, ha, he⟩ := isPreconnected_Ioo.intermediate_value_Ioi
    (le_principal_iff.mpr (Ioo_mem_nhdsLT (zero_lt_one' ℝ)))
    (le_principal_iff.mpr (Ioo_mem_nhdsGT (zero_lt_one' ℝ))) hc h₁ h₀ hw
  refine ⟨a, ⟨ha, he⟩, ?_⟩
  rintro b ⟨hb, hbw⟩
  exact (frontier_strictAnti hD).injOn hb ha (hbw.trans he.symm)

end AssetPricing.JointBound
