/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.EquityPremium
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A two-state disaster economy

In the disaster state consumption halves and the risky asset pays zero.
All moments are computed using the two point masses of the Bernoulli measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AssetPricing.Disaster

/-- The disaster (`true`) has probability 1/2501 and normal times have probability 2500/2501. -/
def P : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2501, by constructor <;> norm_num⟩

/-- The two state probabilities sum to one. -/
instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

/-- Log consumption growth is zero in normal times and minus log two in a disaster. -/
def X (ω : Bool) : ℝ := if ω then -Real.log 2 else 0

/-- A claim with no disaster payoff and unit unconditional mean gross return. -/
def R (ω : Bool) : ℝ := if ω then 0 else 2501 / 2500

/-- The gross risk-free return is the reciprocal mean discount factor. -/
def Rf : ℝ := 2501 / 2532

/-- The CRRA discount factor for discount parameter one and risk aversion five. -/
def m : Bool → ℝ := crraSDF 1 5 X

/-- Every real payoff in the two-state economy is square integrable. -/
theorem memLp_two (f : Bool → ℝ) : MemLp f 2 P := by
  apply (memLp_two_iff_integrable_sq (measurable_of_finite f).aestronglyMeasurable).2
  exact integrable_bernoulliMeasure _ _ _ _

/-- Integration is a weighted sum with the disaster and normal-state probabilities. -/
theorem integral_P (f : Bool → ℝ) :
    (∫ ω, f ω ∂P) = 1 / 2501 * f true + 2500 / 2501 * f false := by
  rw [P, integral_bernoulliMeasure]
  change (1 / 2501 : ℝ) * f true + (1 - 1 / 2501) * f false = _
  norm_num

/-- The standard deviation equals the absolute payoff difference times 50/2501. -/
theorem volatility (f : Bool → ℝ) :
    Real.sqrt (variance f P) = 50 * |f false - f true| / 2501 := by
  have hv : variance f P = (50 * (f false - f true) / 2501) ^ 2 := by
    rw [variance_eq_sub (memLp_two f), integral_P, integral_P]
    simp only [Pi.pow_apply]
    ring
  rw [hv, Real.sqrt_sq_eq_abs, abs_div, abs_mul]
  norm_num

/-- Halving consumption multiplies marginal utility by 32. -/
theorem m_true : m true = 32 := by
  change 1 * Real.exp (-5 * -Real.log 2) = 32
  rw [neg_mul_neg, Real.exp_ofNat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The discount factor is one when consumption is unchanged. -/
theorem m_false : m false = 1 := by simp [m, crraSDF, X]

/-- The discounted risky return has expectation one. -/
theorem priced_return : (∫ ω, m ω * R ω ∂P) = 1 := by
  rw [integral_P]
  norm_num [R, m_false]

/-- The mean discount factor prices the risk-free return. -/
theorem priced_risk_free : (∫ ω, m ω ∂P) * Rf = 1 := by
  rw [integral_P, m_true, m_false, Rf]
  norm_num

/-- Exact volatility of log consumption growth. -/
theorem consumption_vol : Real.sqrt (variance X P) = 50 * Real.log 2 / 2501 := by
  rw [volatility]
  simp [X, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

/-- Consumption growth is nonconstant. -/
theorem consumption_vol_pos : 0 < Real.sqrt (variance X P) := by
  rw [consumption_vol]
  exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by norm_num)

/-- Log consumption growth has volatility strictly below two percent. -/
theorem consumption_vol_lt : Real.sqrt (variance X P) < 0.02 := by
  rw [consumption_vol]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- The weak inequality matches the volatility hypothesis of the Gaussian bound. -/
theorem consumption_vol_le : Real.sqrt (variance X P) ≤ 0.02 :=
  consumption_vol_lt.le

/-- The risky return has unit mean. -/
theorem mean_return : (∫ ω, R ω ∂P) = 1 := by
  rw [integral_P]
  norm_num [R]

/-- The risky return has standard deviation 1/50. -/
theorem return_vol : Real.sqrt (variance R P) = 1 / 50 := by
  rw [volatility]
  norm_num [R]

/-- The exact absolute Sharpe ratio implied by the two state prices. -/
theorem sharpe_eq : |P[R] - Rf| / Real.sqrt (variance R P) = 1550 / 2532 := by
  rw [mean_return, return_vol, Rf]
  norm_num

/-- The absolute Sharpe ratio strictly exceeds 0.4 despite modest risk aversion. -/
theorem sharpe_gt : (0.4 : ℝ) < |P[R] - Rf| / Real.sqrt (variance R P) := by
  rw [sharpe_eq]
  norm_num

/-- The weak inequality matches the Sharpe hypothesis of the Gaussian bound. -/
theorem sharpe_ge : (0.4 : ℝ) ≤ |P[R] - Rf| / Real.sqrt (variance R P) :=
  sharpe_gt.le

/-- The two-state return attains the general Hansen–Jagannathan bound. -/
theorem sharpe_eq_sdf_vol :
    |P[R] - Rf| / Real.sqrt (variance R P) = Real.sqrt (variance m P) / P[m] := by
  rw [sharpe_eq, volatility, integral_P m, m_true, m_false]
  norm_num

/-- A Gaussian law would have the observed variance and would force 19 < |5|. -/
theorem not_gaussian (μ : ℝ) (v : ℝ≥0) : ¬ HasLaw X (gaussianReal μ v) P := by
  intro hX
  have hv : variance X P = (v : ℝ) := hX.variance_eq.trans variance_id_gaussianReal
  let σ := Real.sqrt (variance X P)
  have heq : v = ⟨σ ^ 2, sq_nonneg σ⟩ := by
    apply Subtype.ext
    exact hv.symm.trans (Real.sq_sqrt (variance_nonneg X P)).symm
  rw [heq] at hX
  have h := equity_premium_puzzle (β := 1) (γ := 5) (R := R) (Rf := Rf) (σ := σ)
    hX consumption_vol_pos consumption_vol_le (by norm_num) priced_return priced_risk_free sharpe_ge
  norm_num at h

/-- Without Gaussian log growth the two pricing equations and observed thresholds can
hold even when the CRRA coefficient lies strictly below the Gaussian bound. -/
theorem disaster_counterexample :
    (∫ ω, m ω * R ω ∂P) = 1 ∧ P[m] * Rf = 1 ∧
    0 < Real.sqrt (variance X P) ∧ Real.sqrt (variance X P) ≤ 0.02 ∧
    0.4 ≤ |P[R] - Rf| / Real.sqrt (variance R P) ∧
    |(5 : ℝ)| < Real.sqrt (Real.log (1 + 0.4 ^ 2)) / Real.sqrt (variance X P) := by
  refine ⟨priced_return, priced_risk_free, consumption_vol_pos, consumption_vol_le, sharpe_ge, ?_⟩
  exact lt_trans (by norm_num : |(5 : ℝ)| < 19)
    (nineteen_lt_gamma_bound consumption_vol_pos consumption_vol_le (le_refl 0.4))

end AssetPricing.Disaster
