/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.PremiumDecomposition
public import AssetPricing.OptionStrip
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Martin's option-implied lower bound on the equity premium

Strikes are quoted in units of gross return for a claim with initial price one.
The maturity in years is `τ`. We derive the annualized bound from the option
prices, including the exchange of the strike integral and expectation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace AssetPricing.Martin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Put prices at return strike `k`, discounted with the pricing kernel. -/
def putPrice (P : Measure Ω) (m R : Ω → ℝ) (k : ℝ) : ℝ :=
  ∫ ω, m ω * max (k - R ω) 0 ∂P

/-- Call prices at return strike `k`, discounted with the same kernel. -/
def callPrice (P : Measure Ω) (m R : Ω → ℝ) (k : ℝ) : ℝ :=
  ∫ ω, m ω * max (R ω - k) 0 ∂P

/-- Total price integrated over puts below the forward and calls above the forward. -/
def stripPrice (P : Measure Ω) (m R : Ω → ℝ) (Rf : ℝ) : ℝ :=
  (∫ k in Set.Ioc 0 Rf, putPrice P m R k) + ∫ k in Set.Ioi Rf, callPrice P m R k

/-- Annualized squared SVIX from option prices, as in Martin (2017), equation (12). -/
def svixSq (P : Measure Ω) (m R : Ω → ℝ) (Rf τ : ℝ) : ℝ :=
  2 * stripPrice P m R Rf / (τ * Rf)

variable {P : Measure Ω} {m R : Ω → ℝ} {Rf τ : ℝ}

/-- A nonnegative strip is integrable on the product space when the integral
in every relevant state is dominated by an integrable random variable. -/
private theorem strip_integrable {ν : Measure ℝ} [SFinite ν] {D : Ω → ℝ}
    {f : Ω → ℝ → ℝ} (hf : Measurable (uncurry f)) (hd : Integrable D P)
    (h : ∀ᵐ ω ∂P, Integrable (f ω) ν ∧ (∀ k, 0 ≤ f ω k) ∧ (∫ k, f ω k ∂ν) ≤ D ω) :
    Integrable (uncurry f) (P.prod ν) := by
  have hfm : AEStronglyMeasurable (uncurry f) (P.prod ν) := hf.aestronglyMeasurable
  refine (integrable_prod_iff hfm).mpr ⟨h.mono fun _ hω ↦ hω.1, ?_⟩
  apply hd.mono' hfm.norm.integral_prod_right'
  filter_upwards [h] with ω hω
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hω.2.1 _)]
  exact hω.2.2

variable [IsProbabilityMeasure P]

/-- Price the static replication by Fubini. In particular, the unbounded call
strip requires no assumption on the largest possible strike or return. -/
theorem strip_replication (hm : Measurable m) (hR : Measurable R)
    (hm₀ : ∀ᵐ ω ∂P, 0 ≤ m ω) (hR₀ : ∀ᵐ ω ∂P, 0 ≤ R ω) (hF : 0 < Rf)
    (hd : Integrable (fun ω ↦ m ω * (R ω - Rf) ^ 2) P) :
    2 * stripPrice P m R Rf = ∫ ω, m ω * (R ω - Rf) ^ 2 ∂P := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 Rf)
  let κ : Measure ℝ := volume.restrict (Set.Ioi Rf)
  let f : Ω → ℝ → ℝ := fun ω k ↦ m ω * max (k - R ω) 0
  let g : Ω → ℝ → ℝ := fun ω k ↦ m ω * max (R ω - k) 0
  have hp : Measurable (uncurry f) :=
    (hm.comp measurable_fst).mul
      ((measurable_snd.sub (hR.comp measurable_fst)).max measurable_const)
  have hc : Measurable (uncurry g) :=
    (hm.comp measurable_fst).mul
      (((hR.comp measurable_fst).sub measurable_snd).max measurable_const)
  have hrep (ω : Ω) (hr : 0 ≤ R ω) :
      2 * ((∫ k, f ω k ∂ν) + ∫ k, g ω k ∂κ) = m ω * (R ω - Rf) ^ 2 := by
    unfold f g ν κ
    rw [integral_const_mul, integral_const_mul, ← mul_add, mul_left_comm,
      OptionStrip.replicate hr hF]
  have hfp (ω : Ω) (hx : 0 ≤ m ω) : ∀ k, 0 ≤ f ω k :=
    fun _ ↦ mul_nonneg hx (le_max_right _ _)
  have hgp (ω : Ω) (hx : 0 ≤ m ω) : ∀ k, 0 ≤ g ω k :=
    fun _ ↦ mul_nonneg hx (le_max_right _ _)
  have hput (ω : Ω) (hx : 0 ≤ m ω) : 0 ≤ ∫ k, f ω k ∂ν :=
    integral_nonneg fun k ↦ hfp ω hx k
  have hcall (ω : Ω) (hx : 0 ≤ m ω) : 0 ≤ ∫ k, g ω k ∂κ :=
    integral_nonneg fun k ↦ hgp ω hx k
  have hi : Integrable (uncurry f) (P.prod ν) := by
    apply strip_integrable hp hd
    filter_upwards [hm₀, hR₀] with ω hx hr
    refine ⟨(OptionStrip.put_integrable hr hF).const_mul _, hfp ω hx, ?_⟩
    linarith [hrep ω hr, hput ω hx, hcall ω hx]
  have hj : Integrable (uncurry g) (P.prod κ) := by
    apply strip_integrable hc hd
    filter_upwards [hm₀, hR₀] with ω hx hr
    refine ⟨(OptionStrip.call_integrable hr hF).const_mul _, hgp ω hx, ?_⟩
    linarith [hrep ω hr, hput ω hx, hcall ω hx]
  have hi' : Integrable (fun ω ↦ ∫ k, f ω k ∂ν) P := hi.integral_prod_left
  have hj' : Integrable (fun ω ↦ ∫ k, g ω k ∂κ) P := hj.integral_prod_left
  change 2 * ((∫ k, ∫ ω, f ω k ∂P ∂ν) + ∫ k, ∫ ω, g ω k ∂P ∂κ) = _
  rw [← integral_integral_swap hi, ← integral_integral_swap hj,
    ← integral_add hi' hj', ← integral_const_mul]
  exact integral_congr_ae (hR₀.mono hrep)

/-- Assumptions for a single horizon. Nonnegativity is needed only almost everywhere.
No lognormality, diffusion or moment of the undiscounted squared return is assumed. -/
structure PricedMarket (P : Measure Ω) (m R : Ω → ℝ) (Rf : ℝ) : Prop where
  /-- The pricing kernel is measurable. -/
  measurable_kernel : Measurable m
  /-- The gross return is measurable. -/
  measurable_return : Measurable R
  /-- State prices are nonnegative. -/
  kernel_nonneg : ∀ᵐ ω ∂P, 0 ≤ m ω
  /-- Limited liability for the underlying claim. -/
  return_nonneg : ∀ᵐ ω ∂P, 0 ≤ R ω
  /-- Positive gross risk-free return. -/
  rate_pos : 0 < Rf
  /-- The expected return exists. -/
  mean : Integrable R P
  /-- The squared payoff has finite price. -/
  second : Integrable (fun ω ↦ m ω * R ω ^ 2) P
  /-- The underlying has unit price. -/
  asset : P[m * R] = 1
  /-- The bond has unit price. -/
  bond : P[m] * Rf = 1

/-- Martin (2017), equations (11)–(13), in gross-return units. -/
theorem svix_replication (h : PricedMarket P m R Rf) (ht : 0 < τ) :
    τ * Rf * svixSq P m R Rf τ = ∫ ω, m ω * (R ω - Rf) ^ 2 ∂P := by
  rw [svixSq, mul_div_cancel₀ _ (mul_pos ht h.rate_pos).ne']
  exact strip_replication h.measurable_kernel h.measurable_return h.kernel_nonneg
    h.return_nonneg h.rate_pos (discounted_square h.second h.asset h.bond).1

/-- The exact annualized gap between the equity premium and the SVIX forecast. -/
theorem svix_premium_identity (h : PricedMarket P m R Rf) (ht : 0 < τ) :
    (P[R] - Rf) / τ = Rf * svixSq P m R Rf τ - covariance (m * R) R P / τ := by
  rw [premium_decomposition h.mean h.second h.asset h.bond, ← svix_replication h ht,
    sub_div, mul_assoc, mul_div_cancel_left₀ _ ht.ne']

/-- The negative correlation condition is equivalent to the option-implied lower bound. -/
theorem svix_lower_bound_iff (h : PricedMarket P m R Rf) (ht : 0 < τ) :
    Rf * svixSq P m R Rf τ ≤ (P[R] - Rf) / τ ↔ covariance (m * R) R P ≤ 0 := by
  rw [svix_premium_identity h ht, le_sub_self_iff, div_le_iff₀ ht, zero_mul]

/-- Martin (2017), equation (15), under the negative correlation condition. -/
theorem svix_lower_bound (h : PricedMarket P m R Rf) (ht : 0 < τ)
    (hNCC : covariance (m * R) R P ≤ 0) :
    Rf * svixSq P m R Rf τ ≤ (P[R] - Rf) / τ :=
  (svix_lower_bound_iff h ht).mpr hNCC

end AssetPricing.Martin
