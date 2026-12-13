/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.FiniteEconomy

/-!
# Risk premia in a finite economy

The pricing equations give the covariance formula even for a constant discount factor.
-/

@[expose] public section

noncomputable section

namespace AssetPricing.FiniteEconomy

variable {Ω : Type*} [Fintype Ω] (e : FiniteEconomy Ω)

/-- A gross return is priced when its discounted payoff has unit expectation. -/
def IsPriced (R : Ω → ℝ) : Prop := e.E (fun ω ↦ e.m ω * R ω) = 1

/-- A constant gross return is risk-free and priced at one. -/
def IsRiskFree (Rf : ℝ) : Prop := e.E e.m * Rf = 1

variable {R : Ω → ℝ} {Rf : ℝ}

/-- The risk premium equals minus the risk-free return times covariance with the SDF. -/
theorem risk_premium (hR : e.IsPriced R) (hf : e.IsRiskFree Rf) :
    e.E R - Rf = -Rf * e.cov e.m R := by
  unfold IsPriced at hR
  unfold IsRiskFree at hf
  rw [cov, hR, neg_mul, mul_sub, mul_one, ← mul_assoc, mul_comm Rf, hf, one_mul, neg_sub]

end AssetPricing.FiniteEconomy
