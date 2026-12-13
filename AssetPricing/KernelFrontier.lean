/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.ConsumptionFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a pointwise log inequality to a volatility bound

Normalize the pricing kernel to Z = Fm, so its mean is one. The quadratic
(x - D)(x - a) has expectation Var(Z) - (D - 1)(1 - a). Its sign at a
candidate optimum makes a lower bound for a covariance especially useful.
-/

public section

open MeasureTheory ProbabilityTheory
open AssetPricing.ConsumptionFloor

namespace AssetPricing.JointBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z X R : Ω → ℝ} {a D k q c β γ ℓ F s : ℝ}

/-- Integrate the quadratic minorant. The linear term in the centered kernel
vanishes, leaving a comparison between variance and the cost of consumption risk. -/
theorem covariance_certificate (hZ : MemLp Z 2 P) (hX : MemLp X 2 P) (hμ : P[Z] = 1)
    (hp : ∀ᵐ ω ∂P, q * ((Z ω - D) * (Z ω - a)) ≤
      (Z ω - 1) * (c - γ * X ω - k * (Z ω - a))) :
    k * variance Z P + q * (variance Z P - (D - 1) * (1 - a)) ≤
      -γ * covariance Z X P := by
  let b := c - γ * P[X] - k * (1 - a) - q * (2 - D - a)
  have hz : MemLp (fun ω ↦ Z ω - P[Z]) 2 P := hZ.sub (memLp_const P[Z])
  have hx : MemLp (fun ω ↦ X ω - P[X]) 2 P := hX.sub (memLp_const P[X])
  have h₁ := hz.integrable_sq.const_mul (k + q)
  have hi : Integrable (fun ω ↦ (Z ω - P[Z]) * (X ω - P[X])) P :=
    hz.integrable_mul hx
  have h₂ := hi.const_mul γ
  have h₃ := (hz.integrable (by norm_num)).const_mul b
  have h₄ : Integrable (fun _ : Ω ↦ q * ((D - 1) * (1 - a))) P := integrable_const _
  have hzero : (∫ ω, Z ω - P[Z] ∂P) = 0 := by
    rw [integral_sub (hZ.integrable (by norm_num)) (integrable_const _)]
    simp
  have h := integral_mono_ae (h₁.add h₂) (h₃.add h₄) (by
    filter_upwards [hp] with ω hw
    simp only [Pi.add_apply, b]
    rw [hμ]
    linarith only [hw])
  simp only [Pi.add_apply] at h
  rw [integral_add h₁ h₂, integral_add h₃ h₄, integral_const_mul, integral_const_mul,
    integral_const_mul, hzero, integral_const, probReal_univ, one_smul,
    ← variance_eq_integral hZ.aemeasurable] at h
  unfold covariance
  linarith only [h]

/-- A normalized kernel with a log minorant cannot exceed the target volatility
when risk aversion times log growth volatility is at most the target times the secant slope. -/
theorem kernel_vol_bound (hZ : MemLp Z 2 P) (hX : MemLp X 2 P) (hμ : P[Z] = 1)
    (hγ : 0 < γ) (hk : 0 < k) (hq : 0 ≤ q)
    (hp : ∀ᵐ ω ∂P, q * ((Z ω - D) * (Z ω - a)) ≤
      (Z ω - 1) * (c - γ * X ω - k * (Z ω - a)))
    (hs : 0 ≤ s) (hsq : s ^ 2 = (D - 1) * (1 - a))
    (hv : γ * Real.sqrt (variance X P) ≤ s * k) :
    Real.sqrt (variance Z P) ≤ s := by
  by_contra! ht
  have hz := hs.trans_lt ht
  have hgap := pow_le_pow_left₀ hs ht.le 2
  rw [hsq, Real.sq_sqrt (variance_nonneg Z P)] at hgap
  have hlo := covariance_certificate hZ hX hμ hp
  have hc := mul_le_mul_of_nonneg_left
    ((neg_le_abs (covariance Z X P)).trans (abs_cov_le hZ hX)) hγ.le
  have hu := mul_le_mul_of_nonneg_right hv hz.le
  have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht hk) hz
  have hsqZ := congrArg (fun x : ℝ ↦ k * x) (Real.sq_sqrt (variance_nonneg Z P))
  linarith only [hlo, hc, hu, hlt, hsqZ, mul_nonneg hq (sub_nonneg.mpr hgap)]

/-- A log minorant on the range of the normalized kernel bounds the absolute
Sharpe ratio for any square-integrable priced return with nonzero volatility. -/
theorem sharpe_le_of_minorant (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (he : D = F * cap β γ ℓ) (hk : 0 < k) (hq : 0 ≤ q)
    (hp : ∀ x : ℝ, 0 < x → x ≤ D →
      q * ((x - D) * (x - a)) ≤ (x - 1) * (Real.log x - Real.log a - k * (x - a)))
    (hs : 0 ≤ s) (hsq : s ^ 2 = (D - 1) * (1 - a))
    (hX : MemLp X 2 P) (hℓ : ∀ᵐ ω ∂P, ℓ ≤ X ω)
    (hv : γ * Real.sqrt (variance X P) ≤ s * k) (hR : MemLp R 2 P)
    (hprice : (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1)
    (hf : P[crraSDF β γ X] * F = 1) (hσ : 0 < Real.sqrt (variance R P)) :
    |P[R] - F| / Real.sqrt (variance R P) ≤ s := by
  let m := crraSDF β γ X
  let Z := fun ω ↦ F * m ω
  have hm : MemLp m 2 P := memLp_of_bounded (a := 0) (b := cap β γ ℓ)
    (hℓ.mono fun _ hw ↦ ⟨(cap_bounds hβ hγ hw).1.le, (cap_bounds hβ hγ hw).2⟩)
    (((hX.aemeasurable.const_mul (-γ)).exp).const_mul β).aestronglyMeasurable 2
  have hZ : MemLp Z 2 P := hm.const_mul F
  have hμ : P[Z] = 1 := by
    unfold Z
    rw [integral_const_mul, mul_comm]
    exact hf
  have hpos : 0 < P[m] := pos_of_mul_pos_left (by rw [show P[m] * F = 1 from hf]; simp) hF.le
  have hz : ∀ᵐ ω ∂P, q * ((Z ω - D) * (Z ω - a)) ≤
      (Z ω - 1) * (Real.log (F * β) - Real.log a - γ * X ω - k * (Z ω - a)) := by
    filter_upwards [hℓ] with ω hw
    have hb := cap_bounds hβ hγ hw
    have hh := hp (Z ω) (mul_pos hF hb.1) ((mul_le_mul_of_nonneg_left hb.2 hF.le).trans_eq he.symm)
    have hl : Real.log (Z ω) = Real.log (F * β) - γ * X ω := by
      unfold Z m crraSDF
      rw [← mul_assoc, Real.log_mul (mul_pos hF hβ).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hl, sub_right_comm (Real.log (F * β))] at hh
    exact hh
  refine (sharpe_le_sdf_vol hm hR hprice hf hpos hσ).trans ?_
  have heq : Real.sqrt (variance m P) / P[m] = Real.sqrt (variance Z P) := by
    unfold Z
    rw [variance_const_mul, Real.sqrt_mul (sq_nonneg F), Real.sqrt_sq hF.le,
      div_eq_iff hpos.ne', mul_right_comm, mul_comm F, show P[m] * F = 1 from hf, one_mul]
  rw [heq]
  exact kernel_vol_bound hZ hX hμ hγ hk hq hz hs hsq hv

end AssetPricing.JointBound
