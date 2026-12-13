/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.ConsumptionFloor
public import AssetPricing.Thresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-state attainment under a consumption floor and a volatility constraint

The normalized pricing kernel takes values `D` and `a` on opposite sides of
one. Its mean fixes the state probabilities. The risky asset pays only in
the high-growth state, attaining the Sharpe bound with a positive premium.
-/

public section

open MeasureTheory ProbabilityTheory
open AssetPricing.ConsumptionFloor

namespace AssetPricing.JointBound

/-- The log spread of the normalized kernel determines the gap in log growth. -/
private theorem growth_spread {β γ F D a : ℝ} {X : Bool → ℝ}
    (hβ : 0 < β) (hF : 0 < F) (hd : F * crraSDF β γ X true = D)
    (ha : F * crraSDF β γ X false = a) :
    γ * (X false - X true) = Real.log D - Real.log a := by
  have hl (ω : Bool) : Real.log (F * crraSDF β γ X ω) =
      Real.log F + (Real.log β + -γ * X ω) := by
    rw [crraSDF, Real.log_mul hF.ne' (mul_pos hβ (Real.exp_pos _)).ne',
      Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [← hd, ← ha, hl, hl]
  ring

/-- For every lower kernel value `0 < a < 1`, a two-state economy attains the
frontier Sharpe ratio and its corresponding consumption volatility. Both state
values of the normalized discount factor are explicit. -/
theorem exists_witness {β γ ℓ F D a : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (he : D = F * cap β γ ℓ) (hD : 1 < D) (ha : 0 < a) (ha' : a < 1) :
    ∃ (P : Measure Bool) (X R : Bool → ℝ), IsProbabilityMeasure P ∧
      (∀ ω, ℓ ≤ X ω) ∧ (∀ ω, 0 ≤ R ω) ∧ P[crraSDF β γ X] * F = 1 ∧
      (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1 ∧ 0 < Real.sqrt (variance R P) ∧
      (P[R] - F) / Real.sqrt (variance R P) = Real.sqrt ((D - 1) * (1 - a)) ∧
      γ * Real.sqrt (variance X P) = Real.sqrt ((D - 1) * (1 - a)) *
        ((Real.log D - Real.log a) / (D - a)) ∧
      F * crraSDF β γ X true = D ∧ F * crraSDF β γ X false = a := by
  -- The odds of the paying state are t⁴ to one.
  have h₁ := sub_pos.mpr ha'
  have hq := div_pos (sub_pos.mpr hD) h₁
  let t := Real.sqrt (Real.sqrt ((D - 1) / (1 - a)))
  have ht : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq)
  have ht₄ : t ^ 4 * (1 - a) = D - 1 := by
    unfold t
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hq.le, div_mul_cancel₀ _ h₁.ne']
  have hs : Real.sqrt ((D - 1) * (1 - a)) = t ^ 2 * (1 - a) := by
    rw [← ht₄, show t ^ 4 * (1 - a) * (1 - a) = (t ^ 2 * (1 - a)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (sq_nonneg t) h₁.le)]
  have hda : D - a = (1 + t ^ 4) * (1 - a) := by linarith only [ht₄]
  -- Invert the two kernel values under the prescribed preferences and floor.
  let m : Bool → ℝ := fun ω ↦ if ω then D / F else a / F
  have hcap : D / F = cap β γ ℓ := (div_eq_iff hF.ne').mpr (by rw [he, mul_comm])
  have hm : ∀ ω, 0 < m ω ∧ m ω ≤ cap β γ ℓ := by
    intro ω
    cases ω
    · exact ⟨div_pos ha hF,
        (div_le_div_of_nonneg_right (ha'.trans hD).le hF.le).trans hcap.le⟩
    · exact ⟨div_pos (zero_lt_one.trans hD) hF, hcap.le⟩
  obtain ⟨X, hx, hkernel⟩ := growth_of_kernel hβ hγ hm
  have hd : F * crraSDF β γ X true = D := by
    rw [hkernel]
    exact mul_div_cancel₀ _ hF.ne'
  have hl : F * crraSDF β γ X false = a := by
    rw [hkernel]
    exact mul_div_cancel₀ _ hF.ne'
  have hgap := growth_spread hβ hF hd hl
  have hxpos : 0 < X false - X true := by
    apply pos_of_mul_pos_right _ hγ.le
    rw [hgap]
    exact sub_pos.mpr (Real.log_lt_log ha (ha'.trans hD))
  -- The nonzero return is the reciprocal price of the high-growth state.
  let r := F * (1 + t ^ 4) / (t ^ 4 * a)
  let R : Bool → ℝ := fun ω ↦ if ω then 0 else r
  have hr : 0 < r := by unfold r; positivity
  have hv : Real.sqrt (variance R (RareDisaster.law t)) = F / (t ^ 2 * a) := by
    rw [RareDisaster.volatility]
    change t ^ 2 * |r - 0| / (1 + t ^ 4) = _
    rw [sub_zero, abs_of_pos hr]
    unfold r
    field_simp
  have hvpos := div_pos hF (mul_pos (pow_pos ht 2) ha)
  refine ⟨RareDisaster.law t, X, R, inferInstance, hx, ?_, ?_, ?_, ?_, ?_, ?_, hd, hl⟩
  · intro ω
    cases ω
    · exact hr.le
    · exact le_rfl
  · rw [hkernel, RareDisaster.mean]
    norm_num [m]
    field_simp
    linarith only [ht₄]
  · rw [hkernel, RareDisaster.mean]
    norm_num [m, R, r]
    field_simp
  · rwa [hv]
  · rw [RareDisaster.mean, hv, hs, div_eq_iff hvpos.ne']
    norm_num [R, r]
    field_simp
  · rw [RareDisaster.volatility, abs_of_pos hxpos, hs, ← hgap, hda]
    field_simp

end AssetPricing.JointBound
