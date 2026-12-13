/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.Thresholds
public import AssetPricing.Lognormal
import Mathlib.Tactic.Ring

/-!
# A consumption floor with a variable risk-free rate

Translate log growth until its minimum equals the floor. The resulting change
in the CRRA discount factor is offset by rescaling both gross returns.
This preserves log growth volatility and the signed Sharpe ratio.
-/

public section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.ConsumptionFloor

open RareDisaster

/-- With a freely varying risk-free return, any floor on log consumption growth
is consistent with arbitrarily small positive growth volatility and arbitrarily
large signed Sharpe ratios, even in a two-state economy with nonnegative returns. -/
theorem exists_high_sharpe {β γ ε S : ℝ} (ℓ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (hε : 0 < ε) (hS : 0 < S) :
    ∃ (P : Measure Bool) (X R : Bool → ℝ) (F : ℝ),
      IsProbabilityMeasure P ∧ 0 < F ∧ (∀ ω, ℓ ≤ X ω) ∧ (∀ ω, 0 ≤ R ω) ∧
      P[crraSDF β γ X] * F = 1 ∧ (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1 ∧
      0 < Real.sqrt (variance X P) ∧ Real.sqrt (variance X P) < ε ∧
      0 < Real.sqrt (variance R P) ∧ S < (P[R] - F) / Real.sqrt (variance R P) := by
  obtain ⟨t, _, _, _, hm, hf, hp, hv, he, hr, hs, _⟩ := exists_rare_disaster hβ hγ hε hS
  let c := ℓ - min (growth β γ t true) (growth β γ t false)
  let X := fun ω ↦ growth β γ t ω + c
  let F := Real.exp (γ * c)
  let R := fun ω ↦ F * payoff ω
  have hF : 0 < F := Real.exp_pos _
  have hscale (ω : Bool) : crraSDF β γ X ω * F = kernel t ω := by
    unfold crraSDF X F
    rw [mul_assoc, ← Real.exp_add,
      show -γ * (growth β γ t ω + c) + γ * c = -γ * growth β γ t ω by ring, hm]
  have hX : variance X (law t) = variance (growth β γ t) (law t) :=
    variance_add_const (measurable_of_finite (growth β γ t)).aestronglyMeasurable c
  have hR : Real.sqrt (variance R (law t)) = F * Real.sqrt (variance payoff (law t)) := by
    unfold R
    rw [variance_const_mul, Real.sqrt_mul (sq_nonneg F), Real.sqrt_sq hF.le]
  refine ⟨law t, X, R, F, inferInstance, hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    have hmin : min (growth β γ t true) (growth β γ t false) ≤ growth β γ t ω := by
      cases ω
      · exact min_le_right _ _
      · exact min_le_left _ _
    exact sub_le_iff_le_add'.mp (sub_le_sub_left hmin ℓ)
  · intro ω
    exact mul_nonneg hF.le (show 0 ≤ payoff ω by cases ω <;> simp [payoff])
  · rw [← integral_mul_const]
    simp_rw [hscale]
    exact hf
  · simp_rw [R, ← mul_assoc, hscale]
    exact hp
  · rwa [hX]
  · rwa [hX]
  · rw [hR]
    exact mul_pos hF hr
  · rw [hR]
    unfold R
    rw [integral_const_mul, ← mul_sub_one, mul_div_mul_left _ _ hF.ne']
    exact hs

end AssetPricing.ConsumptionFloor
