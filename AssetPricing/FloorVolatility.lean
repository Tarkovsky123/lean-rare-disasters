/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.Lognormal
public import AssetPricing.HansenJagannathan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consumption volatility under a floor on log growth

On the half-line above the floor, the CRRA kernel has a bounded slope.
Centering at the kernel evaluated at mean growth gives a distribution-free
Sharpe bound that vanishes with log growth volatility at a fixed interest rate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.ConsumptionFloor

/-- The largest possible CRRA kernel at log growth no lower than `ℓ`. -/
def cap (β γ ℓ : ℝ) : ℝ := β * Real.exp (-γ * ℓ)

variable {β γ ℓ x y : ℝ}

/-- A floor on growth bounds the kernel from above. -/
theorem cap_bounds (hβ : 0 < β) (hγ : 0 < γ) (hx : ℓ ≤ x) :
    0 < cap β γ x ∧ cap β γ x ≤ cap β γ ℓ :=
  ⟨mul_pos hβ (Real.exp_pos _), mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hγ.le))) hβ.le⟩

/-- A tangent inequality for the exponential at the first log growth value. -/
private theorem kernel_diff (hβ : 0 < β) (hγ : 0 < γ) (hx : ℓ ≤ x) (y : ℝ) :
    cap β γ x - cap β γ y ≤ γ * cap β γ ℓ * |x - y| := by
  have h := cap_bounds hβ hγ hx
  have he : cap β γ x * Real.exp (γ * (x - y)) = cap β γ y := by
    rw [cap, cap, mul_assoc, ← Real.exp_add, show -γ * x + γ * (x - y) = -γ * y by ring]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (γ * (x - y))) h.1.le
  rw [he] at ht
  calc
    _ ≤ γ * cap β γ x * (-(x - y)) := by linarith only [ht]
    _ ≤ γ * cap β γ x * |x - y| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg hγ.le h.1.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 hγ.le) (abs_nonneg _)

/-- The CRRA kernel is Lipschitz on the half-line above the floor. -/
theorem kernel_lipschitz (hβ : 0 < β) (hγ : 0 < γ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) :
    |cap β γ x - cap β γ y| ≤ γ * cap β γ ℓ * |x - y| := by
  refine abs_sub_le_iff.mpr ⟨kernel_diff hβ hγ hx y, ?_⟩
  rw [abs_sub_comm x y]
  exact kernel_diff hβ hγ hy x

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X R : Ω → ℝ} {F : ℝ}

/-- The standard deviation of the CRRA kernel is bounded by the standard deviation
of log consumption growth times its maximum slope above the floor. -/
theorem kernel_vol_le (hβ : 0 < β) (hγ : 0 < γ) (hX : MemLp X 2 P)
    (hℓ : ∀ᵐ ω ∂P, ℓ ≤ X ω) :
    Real.sqrt (variance (crraSDF β γ X) P) ≤
      γ * cap β γ ℓ * Real.sqrt (variance X P) := by
  let c := cap β γ P[X]
  let K := γ * cap β γ ℓ
  let m := crraSDF β γ X
  have hK : 0 < K := mul_pos hγ (cap_bounds hβ hγ (le_refl ℓ)).1
  have hμ : ℓ ≤ P[X] := by
    simpa using integral_mono_ae (integrable_const ℓ) (hX.integrable (by norm_num)) hℓ
  have hm : AEStronglyMeasurable m P :=
    (((hX.aemeasurable.const_mul (-γ)).exp).const_mul β).aestronglyMeasurable
  have hm₂ : MemLp m 2 P := memLp_of_bounded (a := 0) (b := cap β γ ℓ)
    (hℓ.mono fun _ hw ↦ ⟨(cap_bounds hβ hγ hw).1.le, (cap_bounds hβ hγ hw).2⟩) hm 2
  have hc : MemLp (fun ω ↦ m ω - c) 2 P := hm₂.sub (memLp_const c)
  have hd : MemLp (fun ω ↦ X ω - P[X]) 2 P := hX.sub (memLp_const P[X])
  have hv : variance m P ≤ K ^ 2 * variance X P := by
    calc
      _ = variance (fun ω ↦ m ω - c) P := (variance_sub_const hm c).symm
      _ ≤ _ := variance_le_expectation_sq hc.aestronglyMeasurable
      _ ≤ ∫ ω, K ^ 2 * (X ω - P[X]) ^ 2 ∂P := by
        refine integral_mono_ae hc.integrable_sq (hd.integrable_sq.const_mul _) ?_
        filter_upwards [hℓ] with ω hx
        have h := pow_le_pow_left₀ (abs_nonneg _) (kernel_lipschitz hβ hγ hx hμ) 2
        rw [sq_abs, mul_pow, sq_abs] at h
        exact h
      _ = _ := by rw [integral_const_mul, variance_eq_integral hX.aemeasurable]
  simpa only [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le] using Real.sqrt_le_sqrt hv

end AssetPricing.ConsumptionFloor
