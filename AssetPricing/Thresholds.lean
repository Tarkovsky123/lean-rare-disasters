/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arbitrarily large Sharpe ratios at small consumption volatility

The two state prices are both 1/2. The probability of a disaster is 1/(1+t⁴).
Changing t leaves the risk-free gross return at one and the risky payoff at zero
or two. For any fixed positive discount parameter and risk aversion, recover
log consumption growth from the state prices. See `exists_rare_disaster`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.RareDisaster

/-- The disaster state is `true`. The construction uses `t > 1`. -/
def law (t : ℝ) : Measure Bool :=
  bernoulliMeasure true false ⟨1 / (1 + t ^ 4), by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      linarith [show 0 ≤ t ^ 4 by positivity]⟩

/-- The two physical probabilities sum to one. -/
instance (t : ℝ) : IsProbabilityMeasure (law t) := by
  unfold law
  infer_instance

/-- The gross risky return is fixed across the family. -/
def payoff (ω : Bool) : ℝ := if ω then 0 else 2

/-- Each state has price one half, so its SDF is half the inverse probability. -/
def kernel (t : ℝ) (ω : Bool) : ℝ :=
  if ω then (1 + t ^ 4) / 2 else (1 + t ^ 4) / (2 * t ^ 4)

/-- Log consumption growth obtained by inverting the CRRA discount factor. -/
def growth (β γ t : ℝ) (ω : Bool) : ℝ :=
  -Real.log (kernel t ω / β) / γ

variable {β γ t : ℝ}

/-- Integration against the two probability weights. -/
theorem mean (t : ℝ) (f : Bool → ℝ) :
    (∫ ω, f ω ∂law t) = (f true + t ^ 4 * f false) / (1 + t ^ 4) := by
  rw [law, integral_bernoulliMeasure]
  change 1 / (1 + t ^ 4) * f true + (1 - 1 / (1 + t ^ 4)) * f false = _
  have hd : 0 < 1 + t ^ 4 := by positivity
  field_simp
  ring

/-- Exact standard deviation of a two-state payoff. -/
theorem volatility (t : ℝ) (f : Bool → ℝ) :
    Real.sqrt (variance f (law t)) = t ^ 2 * |f false - f true| / (1 + t ^ 4) := by
  have h₂ : MemLp f 2 (law t) := by
    apply (memLp_two_iff_integrable_sq (measurable_of_finite f).aestronglyMeasurable).2
    exact integrable_bernoulliMeasure _ _ _ _
  have hd : 0 < 1 + t ^ 4 := by positivity
  have hv : variance f (law t) = (t ^ 2 * (f false - f true) / (1 + t ^ 4)) ^ 2 := by
    rw [variance_eq_sub h₂, mean, mean]
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [hv, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos hd]

/-- Both state prices are strictly positive. -/
theorem kernel_pos (ht : 1 < t) (ω : Bool) : 0 < kernel t ω := by
  have ht₀ : 0 < t := by linarith
  cases ω <;> simp only [kernel, Bool.false_eq_true, ↓reduceIte] <;> positivity

/-- Recover the pricing kernel for the prescribed discount and risk aversion parameters. -/
theorem crra_eq (hβ : 0 < β) (hγ : 0 < γ) (ht : 1 < t) (ω : Bool) :
    β * Real.exp (-γ * growth β γ t ω) = kernel t ω := by
  have h : -γ * growth β γ t ω = Real.log (kernel t ω / β) := by
    unfold growth
    field_simp
  rw [h, Real.exp_log (div_pos (kernel_pos ht ω) hβ), mul_div_cancel₀ _ hβ.ne']

/-- The gross risk-free return is one. -/
theorem priced_bond (ht : 1 < t) : (∫ ω, kernel t ω ∂law t) = 1 := by
  have ht₀ : 0 < t := by linarith
  rw [mean]
  norm_num [kernel]
  field_simp
  ring

/-- The risky payoff has unit price. -/
theorem priced_payoff (ht : 1 < t) :
    (∫ ω, kernel t ω * payoff ω ∂law t) = 1 := by
  have ht₀ : 0 < t := by linarith
  rw [mean]
  norm_num [kernel, payoff]
  field_simp

/-- The gap in log consumption growth is independent of the discount parameter. -/
theorem growth_gap (hβ : 0 < β) (ht : 1 < t) :
    growth β γ t false - growth β γ t true = 4 * Real.log t / γ := by
  have ht₀ : 0 < t := by linarith
  have hratio : kernel t true / β = t ^ 4 * (kernel t false / β) := by
    norm_num [kernel]
    field_simp
  rw [growth, growth, hratio, Real.log_mul (by positivity)
    (div_pos (kernel_pos ht false) hβ).ne', Real.log_pow]
  norm_num
  ring

/-- An exact expression for log consumption volatility. -/
theorem growth_vol (hβ : 0 < β) (hγ : 0 < γ) (ht : 1 < t) :
    Real.sqrt (variance (growth β γ t) (law t)) =
      4 * t ^ 2 * Real.log t / (γ * (1 + t ^ 4)) := by
  rw [volatility, growth_gap hβ ht, abs_of_pos (div_pos
    (mul_pos (by norm_num) (Real.log_pos ht)) hγ), ← div_div]
  ring

/-- The risky return has strictly positive volatility. -/
theorem payoff_vol_pos (ht : 1 < t) : 0 < Real.sqrt (variance payoff (law t)) := by
  have ht₀ : 0 < t := by linarith
  rw [volatility]
  norm_num [payoff]
  positivity

/-- The signed Sharpe ratio of the fixed risky payoff. -/
theorem sharpe_eq (ht : 1 < t) :
    ((∫ ω, payoff ω ∂law t) - 1) / Real.sqrt (variance payoff (law t)) =
      (t ^ 4 - 1) / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  rw [mean, volatility]
  norm_num [payoff]
  field_simp
  ring

/-- The payoff attains the SDF volatility bound for every member of the family. -/
theorem sharpe_eq_kernel_vol (ht : 1 < t) :
    ((∫ ω, payoff ω ∂law t) - 1) / Real.sqrt (variance payoff (law t)) =
      Real.sqrt (variance (kernel t) (law t)) / (∫ ω, kernel t ω ∂law t) := by
  have ht₀ : 0 < t := by linarith
  have hle : kernel t false ≤ kernel t true := by
    norm_num [kernel]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith [one_le_pow₀ ht.le (n := 4)])
  rw [sharpe_eq ht, priced_bond ht, div_one, volatility, abs_of_nonpos (sub_nonpos.mpr hle)]
  norm_num [kernel]
  field_simp

/-- The physical probability of the state in which the risky return vanishes. -/
theorem disaster_probability (t : ℝ) : (law t).real {true} = 1 / (1 + t ^ 4) := by
  unfold law
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
    (by simp) (by simp)

/-- The elementary estimate log t < t gives a sufficient scale for any volatility cap. -/
theorem growth_vol_lt {ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) (ht : 1 < t)
    (hscale : 4 / (γ * ε) < t) :
    Real.sqrt (variance (growth β γ t) (law t)) < ε := by
  have ht₀ : 0 < t := by linarith
  have hlog : Real.log t < t := by linarith [Real.log_le_sub_one_of_pos ht₀]
  have hs := (div_lt_iff₀ (by positivity : 0 < γ * ε)).mp hscale
  rw [growth_vol hβ hγ ht, div_lt_iff₀ (by positivity)]
  calc
    4 * t ^ 2 * Real.log t < 4 * t ^ 2 * t := by gcongr
    _ = 4 * t ^ 3 := by ring
    _ < (t * (γ * ε)) * t ^ 3 := mul_lt_mul_of_pos_right hs (by positivity)
    _ < ε * (γ * (1 + t ^ 4)) := by linarith [mul_pos hγ hε]

/-- A scale above 2S + 1 makes the signed Sharpe ratio exceed S. -/
theorem sharpe_gt {S : ℝ} (ht : 1 < t) (hs : 2 * S + 1 < t) :
    S < ((∫ ω, payoff ω ∂law t) - 1) / Real.sqrt (variance payoff (law t)) := by
  have ht₀ : 0 < t := by linarith
  have ht₂ : t < t ^ 2 := by nlinarith
  rw [sharpe_eq ht, lt_div_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_right (hs.trans ht₂) (by positivity : 0 < t ^ 2)]

/-- For fixed positive CRRA parameters, a disaster can be arbitrarily rare and log growth
arbitrarily stable while the signed Sharpe ratio exceeds any target. The same example
violates the Gaussian lower bound evaluated at the target and attains the SDF bound. -/
theorem exists_rare_disaster {ε S : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hε : 0 < ε) (hS : 0 < S) :
    ∃ t : ℝ, 1 < t ∧
      0 < (law t).real {true} ∧ (law t).real {true} < ε ∧
      (∀ ω, β * Real.exp (-γ * growth β γ t ω) = kernel t ω) ∧
      (∫ ω, kernel t ω ∂law t) = 1 ∧ (∫ ω, kernel t ω * payoff ω ∂law t) = 1 ∧
      0 < Real.sqrt (variance (growth β γ t) (law t)) ∧
      Real.sqrt (variance (growth β γ t) (law t)) < ε ∧
      0 < Real.sqrt (variance payoff (law t)) ∧
      S < ((∫ ω, payoff ω ∂law t) - 1) / Real.sqrt (variance payoff (law t)) ∧
      ((∫ ω, payoff ω ∂law t) - 1) / Real.sqrt (variance payoff (law t)) =
        Real.sqrt (variance (kernel t) (law t)) / (∫ ω, kernel t ω ∂law t) ∧
      γ < Real.sqrt (Real.log (1 + S ^ 2)) / Real.sqrt (variance (growth β γ t) (law t)) := by
  let δ := min ε (Real.sqrt (Real.log (1 + S ^ 2)) / γ)
  have hδ : 0 < δ := lt_min hε (div_pos (Real.sqrt_pos.mpr
    (Real.log_pos (by linarith [pow_pos hS 2]))) hγ)
  obtain ⟨t, ht⟩ := exists_gt (max (2 * S + 1) (max (1 / ε) (4 / (γ * δ))))
  obtain ⟨hs, h⟩ := max_lt_iff.mp ht
  obtain ⟨hp, hscale⟩ := max_lt_iff.mp h
  have ht₁ : 1 < t := by linarith
  have ht₀ : 0 < t := by linarith
  have hv : 0 < Real.sqrt (variance (growth β γ t) (law t)) := by
    rw [growth_vol hβ hγ ht₁]
    have := Real.log_pos ht₁
    positivity
  have hvol := growth_vol_lt hβ hγ hδ ht₁ hscale
  refine ⟨t, ht₁, ?_, ?_, crra_eq hβ hγ ht₁, priced_bond ht₁, priced_payoff ht₁,
    hv, hvol.trans_le (min_le_left _ _), payoff_vol_pos ht₁, sharpe_gt ht₁ hs,
    sharpe_eq_kernel_vol ht₁, ?_⟩
  · rw [disaster_probability]
    positivity
  · rw [disaster_probability, div_lt_iff₀ (by positivity)]
    have ht₄ : t ≤ t ^ 4 := by simpa using pow_le_pow_right₀ ht₁.le (by decide : 1 ≤ 4)
    linarith [(div_lt_iff₀ hε).mp hp, mul_le_mul_of_nonneg_left ht₄ hε.le]
  · rw [lt_div_iff₀ hv, mul_comm]
    exact (lt_div_iff₀ hγ).mp (hvol.trans_le (min_le_right _ _))

end AssetPricing.RareDisaster
