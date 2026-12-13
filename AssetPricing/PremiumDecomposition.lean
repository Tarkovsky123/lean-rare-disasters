/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Ring

/-!
# Martin's premium decomposition

Work at one pricing date on a probability space. Only the first physical
moment and the second discounted moment of the return are required.
-/

public section

open MeasureTheory ProbabilityTheory

namespace AssetPricing.Martin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {m R : Ω → ℝ} {Rf : ℝ}

/-- A centered discounted second moment is integrable under the two pricing equations. -/
theorem discounted_square (h2 : Integrable (fun ω ↦ m ω * R ω ^ 2) P)
    (hprice : P[m * R] = 1) (hf : P[m] * Rf = 1) :
    Integrable (fun ω ↦ m ω * (R ω - Rf) ^ 2) P ∧
    (∫ ω, m ω * (R ω - Rf) ^ 2 ∂P) = (∫ ω, m ω * R ω ^ 2 ∂P) - Rf := by
  have hm : Integrable m P := Integrable.of_integral_ne_zero (left_ne_zero_of_mul_eq_one hf)
  have hmR : Integrable (m * R) P :=
    Integrable.of_integral_ne_zero (ne_zero_of_eq_one hprice)
  have h₁ := hmR.mul_const (2 * Rf)
  have h₀ := hm.mul_const (Rf ^ 2)
  have hbond : P[m] * Rf ^ 2 = Rf := by rw [sq, ← mul_assoc, hf, one_mul]
  have hsplit : (fun ω ↦ m ω * (R ω - Rf) ^ 2) =
      fun ω ↦ m ω * R ω ^ 2 - (m * R) ω * (2 * Rf) + m ω * Rf ^ 2 := by
    funext ω
    simp only [Pi.mul_apply]
    ring
  rw [hsplit]
  refine ⟨(h2.sub h₁).add h₀, ?_⟩
  rw [integral_add (h2.sub' h₁) h₀, integral_sub h2 h₁, integral_mul_const,
    integral_mul_const, hprice, hbond]
  ring

variable [IsProbabilityMeasure P]

/-- Covariance with a unit-mean discounted return needs only an integrable cross moment. -/
theorem covariance_discounted (hR : Integrable R P)
    (h2 : Integrable (fun ω ↦ m ω * R ω ^ 2) P) (hprice : P[m * R] = 1) :
    covariance (m * R) R P = (∫ ω, m ω * R ω ^ 2 ∂P) - P[R] := by
  have hmR : Integrable (m * R) P :=
    Integrable.of_integral_ne_zero (ne_zero_of_eq_one hprice)
  have hsplit : (fun ω ↦ ((m * R) ω - 1) * (R ω - P[R])) =
      fun ω ↦ (m ω * R ω ^ 2 - R ω) - ((m * R) ω - 1) * P[R] := by
    funext ω
    simp only [Pi.mul_apply]
    ring
  rw [covariance, hprice, hsplit, integral_sub (h2.sub' hR)
    ((hmR.sub' (integrable_const 1)).mul_const P[R]), integral_sub h2 hR, integral_mul_const,
    integral_sub hmR (integrable_const 1), hprice]
  simp

/-- Martin (2017), equation (4), with the risk-neutral variance divided by the gross
risk-free return expressed as the price of the centered squared payoff. -/
theorem premium_decomposition (hR : Integrable R P)
    (h2 : Integrable (fun ω ↦ m ω * R ω ^ 2) P)
    (hprice : P[m * R] = 1) (hf : P[m] * Rf = 1) :
    P[R] - Rf = (∫ ω, m ω * (R ω - Rf) ^ 2 ∂P) - covariance (m * R) R P := by
  rw [(discounted_square h2 hprice hf).2, covariance_discounted hR h2 hprice]
  ring

end AssetPricing.Martin
