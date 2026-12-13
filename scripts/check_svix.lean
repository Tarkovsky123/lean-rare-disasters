import AssetPricing.SVIXExample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Regression tests for Martin's bound. Hold the physical probability and the payoff
fixed. Varying the relative state prices gives both signs of the correction and
a nonconstant return at equality. All calculations use exact real numbers.
-/

open MeasureTheory ProbabilityTheory AssetPricing
open AssetPricing.Martin
open AssetPricing.Disaster (P integral_P)

noncomputable section
namespace MartinTests

def payoff (ω : Bool) : ℝ := if ω then 1 / 2 else 1
def kernel (z : ℝ) (ω : Bool) : ℝ := if ω then 2 * (1 + z) else (2500 - z) / 2500
def rate (z : ℝ) : ℝ := 2501 / (2502 + z)

variable {z : ℝ}

theorem market (hl : -1 ≤ z) (hu : z ≤ 2500) : PricedMarket P (kernel z) payoff (rate z) where
  measurable_kernel := measurable_of_finite _
  measurable_return := measurable_of_finite _
  kernel_nonneg := Filter.Eventually.of_forall fun ω ↦ by
    cases ω <;> norm_num [kernel] <;> linarith
  return_nonneg := Filter.Eventually.of_forall fun ω ↦ by cases ω <;> norm_num [payoff]
  rate_pos := div_pos (by norm_num) (by linarith)
  mean := integrable_bernoulliMeasure _ _ _ _
  second := integrable_bernoulliMeasure _ _ _ _
  asset := by
    rw [integral_P]
    norm_num [kernel, payoff]
    ring
  bond := by
    rw [integral_P]
    have hd : 0 < 2502 + z := by linarith
    norm_num [kernel, rate]
    field_simp
    ring

theorem exact_gap (hl : -1 ≤ z) (hu : z ≤ 2500) {τ : ℝ} (ht : 0 < τ) :
    (P[payoff] - rate z) / τ - rate z * svixSq P (kernel z) payoff (rate z) τ =
      z / 5002 / τ := by
  have h := market hl hu
  have hc : covariance (kernel z * payoff) payoff P = -(z / 5002) := by
    rw [covariance_discounted h.mean h.second h.asset, integral_P, integral_P]
    norm_num [kernel, payoff]
    ring
  rw [svix_premium_identity h ht, hc, neg_div]
  ring

-- One quarter, one year and two years exercise the annualization convention.
example : (P[payoff] - rate 1) / (1/4) - rate 1 * svixSq P (kernel 1) payoff (rate 1) (1/4)
    = 2 / 2501 := by
  rw [exact_gap (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : (P[payoff] - rate 0) / 1 - rate 0 * svixSq P (kernel 0) payoff (rate 0) 1 = 0 := by
  rw [exact_gap (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : (P[payoff] - rate (-1)) / 2 -
    rate (-1) * svixSq P (kernel (-1)) payoff (rate (-1)) 2 = -(1 / 10004) := by
  rw [exact_gap (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- Boundary cases of the payoff identity.
example : 2 * ((∫ k in Set.Ioc (0 : ℝ) 1, max (k - 0) 0) +
    ∫ k in Set.Ioi (1 : ℝ), max (0 - k) 0) = 1 := by
  rw [OptionStrip.replicate (by norm_num) (by norm_num)]
  norm_num

end MartinTests
