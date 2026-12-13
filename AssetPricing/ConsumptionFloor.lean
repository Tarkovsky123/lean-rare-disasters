/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.CappedKernel
public import AssetPricing.FloorVolatility
public import AssetPricing.SharpWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharp Sharpe ratio bounds under a consumption floor

At fixed preferences and gross risk-free return, the positive ratios
attainable in two states form an open interval. Its upper endpoint bounds
all economies, including those with signed payoffs. With a further limit
on consumption volatility a second, potentially smaller, bound applies.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.ConsumptionFloor

variable {β γ ℓ F S : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X R : Ω → ℝ}

/-- The upper bound applies to the absolute Sharpe ratio on any probability
space. The inequality is strict whenever the risk premium is nonzero. -/
theorem sharpe_of_floor (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (hX : Measurable X) (hℓ : ∀ᵐ ω ∂P, ℓ ≤ X ω) (hR : MemLp R 2 P)
    (hprice : (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1)
    (hf : P[crraSDF β γ X] * F = 1) (hσ : 0 < Real.sqrt (variance R P)) :
    let A := |P[R] - F| / Real.sqrt (variance R P)
    1 + A ^ 2 ≤ cap β γ ℓ * F ∧ (0 < A → 1 + A ^ 2 < cap β γ ℓ * F) :=
  sharpe_of_cap (m := crraSDF β γ X) hF ((hX.const_mul (-γ)).exp.const_mul β)
    (hℓ.mono fun _ hw ↦ cap_bounds hβ hγ hw) hR hprice hf hσ

/-- At a fixed rate, a volatility constraint rules out arbitrarily large
Sharpe ratios even without a parametric assumption on the growth law. -/
theorem sharpe_le_growth_vol (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (hX : MemLp X 2 P) (hℓ : ∀ᵐ ω ∂P, ℓ ≤ X ω) (hR : MemLp R 2 P)
    (hprice : (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1)
    (hf : P[crraSDF β γ X] * F = 1) (hσ : 0 < Real.sqrt (variance R P)) :
    |P[R] - F| / Real.sqrt (variance R P) ≤
      F * (γ * cap β γ ℓ * Real.sqrt (variance X P)) := by
  have hm : MemLp (crraSDF β γ X) 2 P := memLp_of_bounded
    (a := 0) (b := cap β γ ℓ)
    (hℓ.mono fun _ hw ↦ ⟨(cap_bounds hβ hγ hw).1.le, (cap_bounds hβ hγ hw).2⟩)
    (((hX.aemeasurable.const_mul (-γ)).exp).const_mul β).aestronglyMeasurable 2
  have hμ : 0 < P[crraSDF β γ X] :=
    pos_of_mul_pos_left (by rw [hf]; exact zero_lt_one) hF.le
  calc
    _ ≤ _ := sharpe_le_sdf_vol hm hR hprice hf hμ hσ
    _ = F * Real.sqrt (variance (crraSDF β γ X) P) := by
      rw [div_eq_iff hμ.ne', mul_right_comm, mul_comm F, hf, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernel_vol_le hβ hγ hX hℓ) hF.le

/-- A signed Sharpe ratio realized by a nonnegative risky return in a
two-state economy with the specified preferences, floor and risk-free rate. -/
def Attainable (β γ ℓ F S : ℝ) : Prop :=
  ∃ (P : Measure Bool) (X R : Bool → ℝ), IsProbabilityMeasure P ∧
    (∀ ω, ℓ ≤ X ω) ∧ (∀ ω, 0 ≤ R ω) ∧ P[crraSDF β γ X] * F = 1 ∧
    (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1 ∧ 0 < Real.sqrt (variance R P) ∧
    (P[R] - F) / Real.sqrt (variance R P) = S

omit [MeasurableSpace Ω] in
/-- Every strictly positive capped kernel can be implemented by log growth
above the floor for the prescribed CRRA preferences. -/
theorem growth_of_kernel {m : Ω → ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hm : ∀ ω, 0 < m ω ∧ m ω ≤ cap β γ ℓ) :
    ∃ X : Ω → ℝ, (∀ ω, ℓ ≤ X ω) ∧ crraSDF β γ X = m := by
  let X := fun ω ↦ -Real.log (m ω / β) / γ
  refine ⟨X, fun ω ↦ ?_, ?_⟩
  · have he : m ω / β ≤ Real.exp (-γ * ℓ) :=
      (div_le_iff₀ hβ).mpr (by rw [mul_comm]; exact (hm ω).2)
    have hl := (Real.log_le_iff_le_exp (div_pos (hm ω).1 hβ)).mpr he
    exact (le_div_iff₀ hγ).mpr (by linarith)
  · funext ω
    have he : -γ * X ω = Real.log (m ω / β) := by
      unfold X
      field_simp
    rw [crraSDF, he, Real.exp_log (div_pos (hm ω).1 hβ), mul_div_cancel₀ _ hβ.ne']

/-- Positive targets below the bound are attained exactly by a two-state economy.
Strict positivity of the CRRA kernel rules out the upper endpoint. -/
theorem attainable_iff (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F) (hS : 0 < S) :
    Attainable β γ ℓ F S ↔ 1 + S ^ 2 < cap β γ ℓ * F := by
  constructor
  · rintro ⟨P, X, R, hP, hx, _, hf, hp, hv, hs⟩
    have hr : MemLp R 2 P := by
      apply MemLp.of_bound (measurable_of_finite R).aestronglyMeasurable
        (max ‖R false‖ ‖R true‖)
      exact Filter.Eventually.of_forall fun
        | false => le_max_left _ _
        | true => le_max_right _ _
    have hu := (sharpe_of_floor hβ hγ hF (measurable_of_finite X)
      (Filter.Eventually.of_forall hx) hr hp hf hv).2
    have ha := congrArg abs hs
    rw [abs_div, abs_of_pos hv, abs_of_pos hS] at ha
    rw [ha] at hu
    exact hu hS
  · intro hs
    obtain ⟨P, m, R, hP, hm, hr, hf, hp, hv, h⟩ := exists_capped_pair hF hS hs
    obtain ⟨X, hx, he⟩ := growth_of_kernel hβ hγ hm
    refine ⟨P, X, R, hP, hx, hr, ?_, ?_, hv, h⟩
    · rwa [he]
    · rwa [he]

/-- Positive attainable ratios form the open interval up to the sharp bound. -/
theorem positive_range (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F) (ℓ : ℝ) :
    {s : ℝ | 0 < s ∧ Attainable β γ ℓ F s} =
      Set.Ioo 0 (Real.sqrt (cap β γ ℓ * F - 1)) := by
  ext s
  change 0 < s ∧ Attainable β γ ℓ F s ↔ 0 < s ∧ s < _
  by_cases hs : 0 < s
  · rw [attainable_iff hβ hγ hF hs, Real.lt_sqrt hs.le]
    exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
  · simp [hs]

/-- With room for a positive premium the optimal bound is the least upper bound
of the positive two-state ratios, and is itself unattainable. -/
theorem sharp_bound (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (h : 1 < cap β γ ℓ * F) :
    let s := Real.sqrt (cap β γ ℓ * F - 1)
    IsLUB {x : ℝ | 0 < x ∧ Attainable β γ ℓ F x} s ∧ ¬ Attainable β γ ℓ F s := by
  intro s
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr h)
  refine ⟨?_, ?_⟩
  · rw [positive_range hβ hγ hF]
    exact isLUB_Ioo hs
  · rw [attainable_iff hβ hγ hF hs]
    dsimp only [s]
    rw [Real.sq_sqrt (sub_nonneg.mpr h.le)]
    linarith

/-- With a 50% consumption floor, unit discount and gross risk-free rate,
and risk aversion five, a positive target is feasible exactly below √31. -/
theorem half_consumption_iff (hS : 0 < S) :
    Attainable 1 5 (-Real.log 2) 1 S ↔ S < Real.sqrt 31 := by
  rw [attainable_iff (by norm_num) (by norm_num) (by norm_num) hS, cap, neg_mul_neg,
    Real.exp_ofNat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.lt_sqrt hS.le]
  constructor <;> intro h <;> linarith

end AssetPricing.ConsumptionFloor
