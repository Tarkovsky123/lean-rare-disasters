/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite-state economies

The probability weights determine all moments. The stochastic discount factor is
a separate payoff, with no sign restriction built into the economy.
-/

@[expose] public section

noncomputable section

namespace AssetPricing

/-- A finite state space with strictly positive probabilities and a stochastic discount factor. -/
structure FiniteEconomy (Ω : Type*) [Fintype Ω] where
  /-- Probability of each state. -/
  p : Ω → ℝ
  /-- Every state has positive probability. -/
  p_pos : ∀ ω, 0 < p ω
  /-- The probabilities sum to one. -/
  sum_p : ∑ ω, p ω = 1
  /-- Stochastic discount factor. -/
  m : Ω → ℝ

namespace FiniteEconomy

variable {Ω : Type*} [Fintype Ω] (e : FiniteEconomy Ω)

/-- Probability-weighted expectation of a state-contingent payoff. -/
def E (X : Ω → ℝ) : ℝ := ∑ ω, e.p ω * X ω

/-- Covariance as the cross moment less the product of the means. -/
def cov (X Y : Ω → ℝ) : ℝ := e.E (fun ω ↦ X ω * Y ω) - e.E X * e.E Y

/-- Variance is the covariance of a payoff with itself. -/
def variance (X : Ω → ℝ) : ℝ := e.cov X X

/-- Standard deviation of a payoff. -/
def stdDev (X : Ω → ℝ) : ℝ := Real.sqrt (e.variance X)

/-- A constant payoff has its face value as its expectation. -/
@[simp] theorem E_const (c : ℝ) : e.E (fun _ ↦ c) = c := by
  unfold E
  rw [← Finset.sum_mul, e.sum_p, one_mul]

/-- Expectation preserves addition of payoffs. -/
theorem E_add (X Y : Ω → ℝ) : e.E (fun ω ↦ X ω + Y ω) = e.E X + e.E Y := by
  simp only [E, mul_add, Finset.sum_add_distrib]

/-- Expectation preserves differences of payoffs. -/
theorem E_sub (X Y : Ω → ℝ) : e.E (fun ω ↦ X ω - Y ω) = e.E X - e.E Y := by
  simp only [E, mul_sub, Finset.sum_sub_distrib]

/-- A constant multiplier on the left can be taken outside the expectation. -/
theorem E_const_mul (c : ℝ) (X : Ω → ℝ) : e.E (fun ω ↦ c * X ω) = c * e.E X := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- A constant multiplier on the right can be taken outside the expectation. -/
theorem E_mul_const (X : Ω → ℝ) (c : ℝ) : e.E (fun ω ↦ X ω * c) = e.E X * c := by
  unfold E
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- A statewise nonnegative payoff has nonnegative expectation. -/
theorem E_nonneg {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ e.E X :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (e.p_pos ω).le (hX ω)

/-- Covariance is symmetric in the two payoffs. -/
theorem cov_comm (X Y : Ω → ℝ) : e.cov X Y = e.cov Y X := by
  simp only [cov, mul_comm]

/-- Covariance is the expected product of the deviations from the means. -/
theorem cov_eq_centered (X Y : Ω → ℝ) :
    e.cov X Y = e.E (fun ω ↦ (X ω - e.E X) * (Y ω - e.E Y)) := by
  simp only [cov, sub_mul, mul_sub, E_sub, E_const, E_const_mul, E_mul_const, sub_self, sub_zero]

/-- Variance is the expected squared deviation from the mean. -/
theorem variance_eq_centered_sq (X : Ω → ℝ) :
    e.variance X = e.E (fun ω ↦ (X ω - e.E X) ^ 2) := by
  rw [variance, cov_eq_centered]
  simp only [sq]

/-- Variance is nonnegative, including for constant payoffs. -/
theorem variance_nonneg (X : Ω → ℝ) : 0 ≤ e.variance X := by
  rw [variance_eq_centered_sq]
  exact e.E_nonneg fun _ ↦ sq_nonneg _

/-- Standard deviation is nonnegative. -/
theorem stdDev_nonneg (X : Ω → ℝ) : 0 ≤ e.stdDev X :=
  Real.sqrt_nonneg _

/-- Squaring the standard deviation recovers the variance. -/
@[simp] theorem stdDev_sq (X : Ω → ℝ) : e.stdDev X ^ 2 = e.variance X :=
  Real.sq_sqrt (e.variance_nonneg X)

end FiniteEconomy
end AssetPricing
