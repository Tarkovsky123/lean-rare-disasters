/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.HansenJagannathan
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A Sharpe ratio bound from a cap on the pricing kernel

The Bhatia–Davis inequality bounds the second moment of the pricing kernel.
Strict positivity excludes the lower endpoint of its range, so equality forces
the kernel to be constant almost surely.
-/

public section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.ConsumptionFloor

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m R : Ω → ℝ} {F B : ℝ}

/-- A positive measurable pricing kernel with a finite cap is square integrable. -/
theorem memLp_of_cap (hm : Measurable m) (hcap : ∀ᵐ ω ∂P, 0 < m ω ∧ m ω ≤ B) :
    MemLp m 2 P :=
  memLp_of_bounded (a := 0) (b := B) (hcap.mono fun _ h ↦ ⟨h.1.le, h.2⟩)
    hm.aestronglyMeasurable 2

/-- Equality in the second moment bound forces the kernel to equal its cap almost surely. -/
private theorem ae_eq_cap_of_moment_eq (hm : MemLp m 2 P)
    (hcap : ∀ᵐ ω ∂P, 0 < m ω ∧ m ω ≤ B) (heq : P[m ^ 2] = B * P[m]) :
    m =ᵐ[P] fun _ ↦ B := by
  have hle : m ^ 2 ≤ᵐ[P] fun ω ↦ B * m ω := by
    filter_upwards [hcap] with ω hω
    rw [Pi.pow_apply, sq]
    exact mul_le_mul_of_nonneg_right hω.2 hω.1.le
  have hi : Integrable (m ^ 2) P := hm.integrable_sq
  rw [← integral_const_mul] at heq
  have he := (integral_eq_iff_of_ae_le hi ((hm.integrable one_le_two).const_mul B) hle).mp heq
  filter_upwards [hcap, he] with ω hω heω
  apply mul_right_cancel₀ hω.1.ne'
  exact (sq (m ω)).symm.trans heω

/-- A positive pricing kernel capped at `B` bounds the squared absolute Sharpe ratio by
`B * F - 1`. The inequality is strict whenever the risk premium is nonzero. -/
theorem sharpe_of_cap (hF : 0 < F) (hm : Measurable m)
    (hcap : ∀ᵐ ω ∂P, 0 < m ω ∧ m ω ≤ B) (hR : MemLp R 2 P)
    (hprice : (∫ ω, m ω * R ω ∂P) = 1) (hf : P[m] * F = 1)
    (hσ : 0 < Real.sqrt (variance R P)) :
    let A := |P[R] - F| / Real.sqrt (variance R P)
    1 + A ^ 2 ≤ B * F ∧ (0 < A → 1 + A ^ 2 < B * F) := by
  intro A
  have hm₂ := memLp_of_cap hm hcap
  have hμ : 0 < P[m] := pos_of_mul_pos_left (by rw [hf]; exact zero_lt_one) hF.le
  -- The Hansen–Jagannathan inequality gives a lower bound on the second moment.
  have hlo : (1 + A ^ 2) * P[m] ^ 2 ≤ P[m ^ 2] := by
    have hA : 0 ≤ A := div_nonneg (abs_nonneg _) hσ.le
    have hj := sharpe_le_sdf_vol hm₂ hR hprice hf hμ hσ
    have hs := pow_le_pow_left₀ (mul_nonneg hA hμ.le) ((le_div_iff₀ hμ).mp hj) 2
    rw [mul_pow, Real.sq_sqrt (variance_nonneg m P), variance_eq_sub hm₂] at hs
    rw [add_mul, one_mul, add_comm]
    exact le_sub_iff_add_le.mp hs
  -- Bhatia–Davis on [0,B] gives the upper bound.
  have hI : ∀ᵐ ω ∂P, m ω ∈ Set.Icc 0 B := hcap.mono fun _ h ↦ ⟨h.1.le, h.2⟩
  have hup := variance_le_sub_mul_sub hI hm.aemeasurable
  rw [variance_eq_sub hm₂, sub_zero, sub_mul, ← sq, sub_le_sub_iff_right] at hup
  have hscale : B * F * P[m] ^ 2 = B * P[m] := by
    rw [sq, mul_assoc B F, ← mul_assoc F, mul_comm F, hf, one_mul]
  have hbound : 1 + A ^ 2 ≤ B * F := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hμ)).mp
    rw [hscale]
    exact hlo.trans hup
  refine ⟨hbound, fun hpos ↦ hbound.lt_of_ne fun heq ↦ ?_⟩
  rw [heq, hscale] at hlo
  have hconst := ae_eq_cap_of_moment_eq hm₂ hcap (le_antisymm hup hlo)
  have hmean : P[m] = B := by simp [integral_congr_ae hconst]
  rw [hmean] at hf
  exact (lt_add_of_pos_right 1 (sq_pos_of_pos hpos)).ne' (heq.trans hf)

end AssetPricing.ConsumptionFloor
