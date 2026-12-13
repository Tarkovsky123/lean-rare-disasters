/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
# Replicating a squared return deviation with options

For a realized gross return `r` and a forward `F`, integrate puts below the
forward and calls above it. Only strikes between `r` and `F` can contribute.
-/

public section

open MeasureTheory

namespace AssetPricing.OptionStrip

/-- Put payoffs vanish at strikes no greater than the realized return. -/
private theorem put_zero {r F k : ℝ} (hk : k ∈ Set.Ioc 0 F \ Set.Ioc r F) :
    max (k - r) 0 = 0 := by
  exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun h ↦ hk.2 ⟨h, hk.1.2⟩))

/-- Put payoffs are integrable over the bounded strike interval up to the forward. -/
theorem put_integrable {r F : ℝ} (hr : 0 ≤ r) (hF : 0 < F) :
    IntegrableOn (fun k : ℝ ↦ max (k - r) 0) (Set.Ioc 0 F) volume := by
  have hi : IntegrableOn (fun k : ℝ ↦ k) (Set.Ioc 0 F) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hF.le).mp (continuous_id.intervalIntegrable _ _)
  refine Integrable.mono' hi
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ hr) hk.1.le

/-- Call payoffs vanish at all strikes above the realized return. -/
private theorem call_zero {r F k : ℝ} (hk : k ∈ Set.Ioi F \ Set.Ioc F r) :
    max (r - k) 0 = 0 := by
  exact max_eq_right (sub_nonpos.mpr (le_of_not_ge fun h ↦ hk.2 ⟨hk.1, h⟩))

/-- Calls above the forward are integrable even though the strike range is unbounded. -/
theorem call_integrable {r F : ℝ} (hr : 0 ≤ r) (hF : 0 < F) :
    IntegrableOn (fun k : ℝ ↦ max (r - k) 0) (Set.Ioi F) volume := by
  have hi : IntegrableOn (fun k : ℝ ↦ max (r - k) 0) (Set.Ioc 0 r) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      (((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable _ _)
  exact (hi.mono_set (Set.Ioc_subset_Ioc_left hF.le)).of_forall_sdiff_eq_zero
    measurableSet_Ioi (fun _ hk ↦ call_zero hk)

/-- Twice the integral of out-of-the-money option payoffs replicates the squared
deviation of the realized gross return from the forward. -/
theorem replicate {r F : ℝ} (hr : 0 ≤ r) (hF : 0 < F) :
    2 * ((∫ k in Set.Ioc 0 F, max (k - r) 0) + ∫ k in Set.Ioi F, max (r - k) 0) =
      (r - F) ^ 2 := by
  have hp : (∫ k in Set.Ioc 0 F, max (k - r) 0) = ∫ k in Set.Ioc r F, k - r := by
    have h := setIntegral_sdiff measurableSet_Ioc (put_integrable hr hF)
      (Set.Ioc_subset_Ioc_left hr)
    rw [setIntegral_eq_zero_of_forall_eq_zero (f := fun k ↦ max (k - r) 0)
      (fun _ hk ↦ put_zero hk)] at h
    refine (sub_eq_zero.mp h.symm).trans ?_
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hk ↦ max_eq_left (sub_nonneg.mpr hk.1.le)
  have hc : (∫ k in Set.Ioi F, max (r - k) 0) = ∫ k in Set.Ioc F r, r - k := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self (fun _ hk ↦ call_zero hk)).trans ?_
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hk ↦ max_eq_left (sub_nonneg.mpr hk.2)
  -- The two disjoint strike ranges form one oriented integral, in either order.
  have hneg : (∫ k in Set.Ioc F r, r - k) = -(∫ k in Set.Ioc F r, k - r) := by
    rw [← integral_neg]
    simp only [neg_sub]
  rw [hp, hc, hneg, ← sub_eq_add_neg]
  change 2 * (∫ k in r..F, k - r) = (r - F) ^ 2
  rw [intervalIntegral.integral_sub (f := fun k : ℝ ↦ k) (g := fun _ ↦ r)
    (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

end AssetPricing.OptionStrip
