import AssetPricing
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Regression tests for the joint floor and volatility constraints.
Use β = 2/3, γ = 2 and F = 3/2. Compute both signs of the extremal
Sharpe ratio directly under an asymmetric law, then compare the positive
value with the maximum for each volatility constraint.
-/

open MeasureTheory ProbabilityTheory
open AssetPricing.ConsumptionFloor AssetPricing.JointBound

noncomputable section
namespace JointTests

/-- The low-growth state has physical probability one third. -/
def law : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 3, by constructor <;> norm_num⟩

/-- The physical probabilities sum to one. -/
instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- Direct integration without using the frontier construction. -/
theorem mean (f : Bool → ℝ) : law[f] = f true / 3 + 2 * f false / 3 := by
  rw [law, integral_bernoulliMeasure]
  change (1 / 3 : ℝ) * f true + (1 - 1 / 3) * f false = _
  ring

/-- All payoffs in the example have finite second moments. -/
theorem second (f : Bool → ℝ) : MemLp f 2 law :=
  (memLp_two_iff_integrable_sq (measurable_of_finite f).aestronglyMeasurable).2
    (integrable_bernoulliMeasure _ _ _ _)

/-- The two growth rates differ by log 2. -/
def growth (ω : Bool) : ℝ := if ω then -Real.log 2 / 2 else Real.log 2 / 2

/-- Each asset pays the reciprocal state price in its paying state. -/
def payoff (b ω : Bool) : ℝ :=
  if b then (if ω then 0 else 9 / 2) else (if ω then 9 / 4 else 0)

/-- Exact volatility from the two growth rates and their probabilities. -/
def budget : ℝ := Real.sqrt 2 * Real.log 2 / 3

/-- The two distinct growth rates give a positive budget. -/
theorem budget_pos : 0 < budget := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold budget
  positivity

/-- The state discount factors are 4/3 and 1/3. Multiplication by F gives 2 and 1/2. -/
theorem kernel (ω : Bool) :
    cap (2 / 3) 2 (growth ω) = if ω then 4 / 3 else 1 / 3 := by
  cases ω
  · change 2 / 3 * Real.exp (-2 * (Real.log 2 / 2)) = 1 / 3
    rw [show -2 * (Real.log 2 / 2) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  · change 2 / 3 * Real.exp (-2 * (-Real.log 2 / 2)) = 4 / 3
    rw [show -2 * (-Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log (by norm_num)]
    norm_num

/-- Check the volatility budget by computing the first two physical moments. -/
theorem growth_vol : Real.sqrt (variance growth law) = budget := by
  have hv : variance growth law = budget ^ 2 := by
    rw [variance_eq_sub (second growth), mean, mean]
    simp only [Pi.pow_apply, budget, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [growth]
    ring
  rw [hv, Real.sqrt_sq budget_pos.le]

/-- The two returns have different standard deviations despite having the same price. -/
theorem return_vol (b : Bool) :
    Real.sqrt (variance (payoff b) law) = (if b then 3 / 2 else 3 / 4) * Real.sqrt 2 := by
  have hv : variance (payoff b) law = ((if b then 3 / 2 else 3 / 4) * Real.sqrt 2) ^ 2 := by
    rw [variance_eq_sub (second (payoff b)), mean, mean, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    cases b <;> norm_num [Pi.pow_apply, payoff]
  rw [hv, Real.sqrt_sq (by cases b <;> norm_num)]

-- Both risky assets are nonnegative.
example (b ω : Bool) : 0 ≤ payoff b ω := by
  cases b <;> cases ω <;> norm_num [payoff]

-- Construct both signed ratios from the two prices and moments, independently of
-- the existence and upper bound theorems.
example (b : Bool) : (if b then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) ∈
    ratios (2 / 3) 2 (-Real.log 2 / 2) (3 / 2) {budget} := by
  have hr : 0 < Real.sqrt (variance (payoff b) law) := by
    rw [return_vol]
    cases b <;> norm_num
  refine ⟨Bool, inferInstance, law, growth, payoff b, inferInstance, second _, ?_,
    Set.mem_singleton_iff.mpr growth_vol, second _, ?_, ?_, hr, ?_⟩
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    cases ω <;> norm_num [growth]
    linarith
  · change (∫ ω, cap (2 / 3) 2 (growth ω) * payoff b ω ∂law) = 1
    rw [mean, kernel, kernel]
    cases b <;> norm_num [payoff]
  · change (∫ ω, cap (2 / 3) 2 (growth ω) ∂law) * (3 / 2) = 1
    rw [mean, kernel, kernel]
    norm_num
  · rw [div_eq_iff hr.ne', mean, return_vol]
    cases b <;> norm_num [payoff] <;> nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The scalar equation has an explicit root for this economy. -/
theorem root : frontier 2 (1 / 2) = Real.sqrt 2 / 2 ∧
    frontier 2 (1 / 2) * logSlope 2 (1 / 2) = 2 * budget := by
  have hf : frontier 2 (1 / 2) = Real.sqrt 2 / 2 := by
    rw [AssetPricing.JointBound.frontier, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 / 2),
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨hf, ?_⟩
  rw [hf, logSlope, Real.log_div one_ne_zero (by norm_num), Real.log_one, budget]
  ring

-- Recover the same maximum from the general theorem for a cap and an exact constraint.
example :
    IsGreatest (ratios (2 / 3) 2 (-Real.log 2 / 2) (3 / 2) (Set.Iic budget)) (Real.sqrt 2 / 2) ∧
    IsGreatest (ratios (2 / 3) 2 (-Real.log 2 / 2) (3 / 2) {budget}) (Real.sqrt 2 / 2) := by
  have hd : (2 : ℝ) = 3 / 2 * cap (2 / 3) 2 (-Real.log 2 / 2) := by
    change (2 : ℝ) = 3 / 2 * cap (2 / 3) 2 (growth true)
    rw [kernel]
    norm_num
  obtain ⟨a, ⟨ha, he, hc, hx⟩, _⟩ := sharp_joint_bound
    (by norm_num) (by norm_num) (by norm_num) budget_pos hd (by norm_num)
  have h : a = 1 / 2 := (frontier_strictAnti (by norm_num : (1 : ℝ) < 2)).injOn
    ha (by norm_num [Set.mem_Ioo]) (he.trans root.2.symm)
  rw [h, root.1] at hc hx
  exact ⟨hc, hx⟩

/-- A feasible boundary gives exactly the singleton {0}, ruling out negative ratios too. -/
theorem only_zero {ℓ : ℝ} {V : Set ℝ} (hd : 1 ≤ 3 / 2 * cap (2 / 3) 2 ℓ) (hv : 0 ∈ V)
    (h : 3 / 2 * cap (2 / 3) 2 ℓ = 1 ∨ V ⊆ Set.Iic 0) :
    ratios (2 / 3) 2 ℓ (3 / 2) V = {0} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨(boundary_maximum (by norm_num) (by norm_num) (by norm_num) hd hv h).1, ?_⟩
  rintro s ⟨Ω, inst, P, X, R, hP, hX, hℓ, hmem, hR, hp, hf, hσ, rfl⟩
  have he := boundary_premium (by norm_num) (by norm_num) (by norm_num) hX hℓ hR hp hf hσ
    (h.imp_right fun hz ↦ le_antisymm (hz hmem) (Real.sqrt_nonneg _))
  rw [he, sub_self, zero_div]

-- Raising the floor to zero gives D = 1. A positive budget is feasible as a cap only.
example : ratios (2 / 3) 2 0 (3 / 2) (Set.Iic budget) = {0} ∧
    ratios (2 / 3) 2 0 (3 / 2) {budget} = ∅ := by
  have hd : 3 / 2 * cap (2 / 3) 2 0 = 1 := by norm_num [cap]
  exact ⟨only_zero hd.ge budget_pos.le (.inl hd),
    no_ratios_of_unit_cap (by norm_num) (by norm_num) (by norm_num) hd
      (by simpa using budget_pos.ne)⟩

-- At D = 2, a zero budget in either formulation allows only the zero ratio.
example : ratios (2 / 3) 2 (-Real.log 2 / 2) (3 / 2) (Set.Iic 0) = {0} ∧
    ratios (2 / 3) 2 (-Real.log 2 / 2) (3 / 2) {0} = {0} := by
  have hd : 1 ≤ 3 / 2 * cap (2 / 3) 2 (-Real.log 2 / 2) := by
    change 1 ≤ 3 / 2 * cap (2 / 3) 2 (growth true)
    rw [kernel]
    norm_num
  constructor
  · exact only_zero hd (by simp) (.inr (Set.Subset.refl _))
  · exact only_zero hd (by simp) (.inr (by simp))

-- At D = 2/3 even the bond fails, regardless of the volatility set.
example (V : Set ℝ) : ratios (2 / 3) 2 0 1 V = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro s ⟨Ω, inst, P, X, R, hP, _, hℓ, _, _, _, hf, _⟩
  have h := one_le_normalized_cap (by norm_num) (by norm_num) (by norm_num) hℓ hf
  norm_num [cap] at h

end JointTests
