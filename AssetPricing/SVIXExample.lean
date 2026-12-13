/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.Disaster
public import AssetPricing.SVIX
import Mathlib.Tactic.NormNum

/-!
# A positive equity premium with a failed SVIX lower bound

In the disaster example the asset pays zero in the state where marginal
utility spikes. Discounting the risky return leaves its payoff unchanged.
-/

public section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.Disaster

/-- All the pricing and integrability conditions in the option formula hold. -/
theorem priced_market : Martin.PricedMarket P m R Rf where
  measurable_kernel := measurable_of_finite _
  measurable_return := measurable_of_finite _
  kernel_nonneg := Filter.Eventually.of_forall fun ω ↦ by
    cases ω <;> norm_num [m_true, m_false]
  return_nonneg := Filter.Eventually.of_forall fun ω ↦ by
    cases ω <;> norm_num [R]
  rate_pos := by norm_num [Rf]
  mean := integrable_bernoulliMeasure _ _ _ _
  second := integrable_bernoulliMeasure _ _ _ _
  asset := priced_return
  bond := priced_risk_free

/-- The discounted return and the return have strictly positive covariance. -/
theorem discounted_covariance : covariance (m * R) R P = 1 / 2500 := by
  rw [Martin.covariance_discounted priced_market.mean priced_market.second
    priced_market.asset, mean_return, integral_P]
  norm_num [R, m_false]

/-- The premium is positive, yet the one-year SVIX forecast exceeds it by exactly
four basis points. This also shows why the sign condition matters. -/
theorem svix_overstates_premium :
    0 < P[R] - Rf ∧ Rf * Martin.svixSq P m R Rf 1 - (P[R] - Rf) = 1 / 2500 := by
  constructor
  · rw [mean_return]
    norm_num [Rf]
  · have h := Martin.svix_premium_identity priced_market (by norm_num : (0 : ℝ) < 1)
    rw [discounted_covariance, div_one, div_one] at h
    rw [h, sub_sub_cancel]

end AssetPricing.Disaster
