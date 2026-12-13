/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.Thresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Attaining a prescribed Sharpe ratio with a capped discount factor

The risky asset pays only in the low marginal utility state. The other state
attains the cap on the discount factor. Choosing the probability odds fixes
the signed Sharpe ratio while keeping both asset prices equal to one.
-/

public section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.ConsumptionFloor

/-- Every positive Sharpe ratio strictly below the cap-implied bound is attained
by a nonnegative two-state return at the prescribed gross risk-free rate. -/
theorem exists_capped_pair {F B S : ℝ} (hF : 0 < F) (hS : 0 < S) (hs : 1 + S ^ 2 < B * F) :
    ∃ (P : Measure Bool) (m R : Bool → ℝ), IsProbabilityMeasure P ∧
      (∀ ω, 0 < m ω ∧ m ω ≤ B) ∧ (∀ ω, 0 ≤ R ω) ∧ P[m] * F = 1 ∧
      (∫ ω, m ω * R ω ∂P) = 1 ∧ 0 < Real.sqrt (variance R P) ∧
      (P[R] - F) / Real.sqrt (variance R P) = S := by
  -- The odds of the paying state are t⁴ to one. Strict slack gives t² > S.
  let t := Real.sqrt ((B * F - 1) / S)
  have hq : S < (B * F - 1) / S := (lt_div_iff₀ hS).mpr (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr (hS.trans hq)
  have ht₂ : t ^ 2 = (B * F - 1) / S := Real.sq_sqrt (hS.trans hq).le
  have hd : 0 < t ^ 2 - S := sub_pos.mpr (ht₂.symm ▸ hq)
  have hcap : (1 + S * t ^ 2) / F = B := by
    rw [div_eq_iff hF.ne', ht₂, mul_div_cancel₀ _ hS.ne']
    ring
  have hlow : (t ^ 2 - S) / (t ^ 2 * F) ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    calc
      t ^ 2 - S ≤ t ^ 2 := sub_le_self _ hS.le
      _ ≤ t ^ 2 * (B * F) := le_mul_of_one_le_right (sq_nonneg t) (by linarith [sq_nonneg S])
      _ = _ := by ring
  let m : Bool → ℝ := fun ω ↦
    if ω then (1 + S * t ^ 2) / F else (t ^ 2 - S) / (t ^ 2 * F)
  let r := F * (1 + t ^ 4) / (t ^ 2 * (t ^ 2 - S))
  let R : Bool → ℝ := fun ω ↦ if ω then 0 else r
  have hr : 0 < r := by unfold r; positivity
  have hv : Real.sqrt (variance R (RareDisaster.law t)) = F / (t ^ 2 - S) := by
    rw [RareDisaster.volatility]
    change t ^ 2 * |r - 0| / (1 + t ^ 4) = _
    rw [sub_zero, abs_of_pos hr]
    unfold r
    field_simp
  refine ⟨RareDisaster.law t, m, R, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    cases ω
    · exact ⟨div_pos hd (by positivity), hlow⟩
    · exact ⟨div_pos (by positivity) hF, hcap.le⟩
  · intro ω
    cases ω
    · exact hr.le
    · exact le_rfl
  · rw [RareDisaster.mean]
    norm_num [m]
    field_simp
    ring
  · rw [RareDisaster.mean]
    norm_num [m, R, r]
    field_simp
  · rw [hv]
    exact div_pos hF hd
  · rw [RareDisaster.mean, hv, div_eq_iff (div_pos hF hd).ne']
    norm_num [R, r]
    field_simp
    ring

end AssetPricing.ConsumptionFloor
