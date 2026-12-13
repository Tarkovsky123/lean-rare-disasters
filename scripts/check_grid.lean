import AssetPricing
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Two markets have identical state prices but different physical probabilities.
The strike grid and both tails therefore have the same prices in both markets.
Only the first market satisfies the negative correlation condition (NCC).
-/

open MeasureTheory ProbabilityTheory
open AssetPricing.Martin AssetPricing.StrikeGrid

noncomputable section
namespace GridTests

/-- Physical probability of the low return in each market. -/
def mass (b : Bool) : ℝ := if b then 1 / 4 else 3 / 8

/-- State `true` realizes the low return. -/
def law (b : Bool) : Measure Bool :=
  bernoulliMeasure true false ⟨mass b, by cases b <;> constructor <;> norm_num [mass]⟩

/-- Each physical law has unit mass. -/
instance (b : Bool) : IsProbabilityMeasure (law b) := by
  unfold law
  infer_instance

/-- Discount factors chosen so each state costs one quarter. -/
def kernel (b ω : Bool) : ℝ :=
  if b then (if ω then 1 else 1 / 3) else (if ω then 2 / 3 else 2 / 5)

/-- Both gross returns lie strictly outside the sampled strike range. -/
def payoff (ω : Bool) : ℝ := if ω then 1 else 3

/-- Physical expectation before discounting. -/
theorem expectation (b : Bool) (f : Bool → ℝ) :
    (∫ ω, f ω ∂law b) = mass b * f true + (1 - mass b) * f false := by
  rw [law, integral_bernoulliMeasure]
  rfl

/-- Every payoff has the same price in both markets. -/
theorem price (b : Bool) (f : Bool → ℝ) :
    (∫ ω, kernel b ω * f ω ∂law b) = (f true + f false) / 4 := by
  rw [expectation]
  cases b <;> norm_num [kernel, mass] <;> ring

/-- Both pricing equations hold at a gross risk-free rate of two. -/
theorem market (b : Bool) : PricedMarket (law b) (kernel b) payoff 2 where
  measurable_kernel := measurable_of_finite _
  measurable_return := measurable_of_finite _
  kernel_nonneg := Filter.Eventually.of_forall fun ω ↦ by
    cases b <;> cases ω <;> norm_num [kernel]
  return_nonneg := Filter.Eventually.of_forall fun ω ↦ by cases ω <;> norm_num [payoff]
  rate_pos := by norm_num
  mean := integrable_bernoulliMeasure _ _ _ _
  second := integrable_bernoulliMeasure _ _ _ _
  asset := by
    change (∫ ω, kernel b ω * payoff ω ∂law b) = 1
    rw [price]
    norm_num [payoff]
  bond := by
    rw [expectation]
    cases b <;> norm_num [kernel, mass]

/-- The two markets sit at equality in NCC and strictly outside it. -/
theorem covariance_eq (b : Bool) :
    covariance (kernel b * payoff) payoff (law b) = if b then 0 else 1 / 4 := by
  have M := market b
  rw [covariance_discounted M.mean M.second M.asset, price, expectation]
  cases b <;> norm_num [payoff, mass]

/-- The full strip costs one half for the quarter, so annualized SVIX² is one. -/
theorem svix_quarter (b : Bool) : svixSq (law b) (kernel b) payoff 2 (1 / 4) = 1 := by
  have hs := svix_replication (market b) (by norm_num : (0 : ℝ) < 1 / 4)
  rw [price] at hs
  norm_num [payoff] at hs
  linarith

/-- Puts at 7/4, 7/4 and 5/4, calls at 5/2 and 21/8. The repeated put has zero weight. -/
def irregular : Grid := ⟨[1 / 4, 0, 1 / 2], [1 / 2, 1 / 8]⟩

/-- The widest interval occurs on both sides. -/
theorem valid : irregular.Valid 2 (1 / 2) := by
  constructor
  · norm_num
  · intro w hw
    simp [irregular] at hw
    rcases hw with rfl | rfl | rfl <;> norm_num
  · intro w hw
    simp [irregular] at hw
    rcases hw with rfl | rfl <;> norm_num
  · norm_num [irregular]

-- Interior of a put interval, the forward, and the first call strike.
example : gridPayoff (3 / 2) 2 irregular = 1 / 8 ∧ gridPayoff 2 2 irregular = 0 ∧
    gridPayoff (5 / 2) 2 irregular = 0 := by
  norm_num [gridPayoff, irregular, lowerSum, max_def]

-- Verify individual discounted quotes before testing their weighted sum.
example (b : Bool) :
    putPrice (law b) (kernel b) payoff (7 / 4) = 3 / 16 ∧
    putPrice (law b) (kernel b) payoff (5 / 4) = 1 / 16 ∧
    callPrice (law b) (kernel b) payoff (5 / 2) = 1 / 8 ∧
    callPrice (law b) (kernel b) payoff (21 / 8) = 3 / 32 := by
  simp only [putPrice, callPrice, price]
  norm_num [payoff, max_def]

/-- Compute directly from the quotes, independently of the replication identity. -/
theorem grid_value (b : Bool) : gridPrice (law b) (kernel b) payoff 2 irregular = 39 / 128 := by
  simp only [gridPrice, irregular, lowerSum, putPrice, callPrice, price]
  norm_num [payoff, max_def]

/-- Both tails contribute, with respective squared shortfalls 1/16 and 9/64. -/
theorem tail_value (b : Bool) :
    tailPrice (law b) (kernel b) payoff (5 / 4) (21 / 8) = 13 / 256 := by
  rw [tailPrice, price]
  norm_num [payoff, max_def]

/-- One-period price error after removing the two tails. -/
def residual (b : Bool) : ℝ :=
  (1 / 4) * 2 * svixSq (law b) (kernel b) payoff 2 (1 / 4) -
    gridPrice (law b) (kernel b) payoff 2 irregular -
    tailPrice (law b) (kernel b) payoff (5 / 4) (21 / 8)

-- The mesh bound applies to both markets regardless of the sign of the covariance.
example (b : Bool) : residual b = 37 / 256 ∧ 0 ≤ residual b ∧ residual b ≤ 1 := by
  constructor
  · rw [residual, svix_quarter, grid_value, tail_value]
    norm_num
  · have he := grid_error (market b) (by norm_num : (0 : ℝ) < 1 / 4) valid
    norm_num [irregular, residual] at he ⊢
    exact he

-- Compare all three quantities in annualized equity premium units.
example (b : Bool) :
    gridPrice (law b) (kernel b) payoff 2 irregular / (1 / 4) = 39 / 32 ∧
    2 * svixSq (law b) (kernel b) payoff 2 (1 / 4) = 2 ∧
    ((∫ ω, payoff ω ∂law b) - 2) / (1 / 4) = if b then 2 else 1 := by
  rw [grid_value, svix_quarter, expectation]
  cases b <;> norm_num [payoff, mass]

-- At NCC equality the annualized premium equals two, above the grid forecast 39/32.
example : gridPrice (law true) (kernel true) payoff 2 irregular / (1 / 4) ≤
    ((∫ ω, payoff ω ∂law true) - 2) / (1 / 4) := by
  have h := grid_lower_bound (market true) (by norm_num : (0 : ℝ) < 1 / 4) valid
    (by rw [covariance_eq]; norm_num)
  exact h.2.1.trans h.2.2

-- Without NCC the same forecast exceeds the annualized premium, which is now one.
example : 0 < covariance (kernel false * payoff) payoff (law false) ∧
    ((∫ ω, payoff ω ∂law false) - 2) / (1 / 4) <
      gridPrice (law false) (kernel false) payoff 2 irregular / (1 / 4) := by
  rw [covariance_eq, grid_value, expectation]
  norm_num [payoff, mass]

-- The discounted third moment is seven. The moment bound need not be tight.
example (b : Bool) : tailPrice (law b) (kernel b) payoff (5 / 4) (21 / 8) ≤ 331 / 96 := by
  have h := tail_le (market b) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    (by norm_num : (0 : ℝ) < 21 / 8) (integrable_bernoulliMeasure _ _ _ _)
  rw [price] at h
  norm_num [payoff] at h ⊢
  exact h

-- A return exactly at either endpoint contributes zero to the tails.
example (b : Bool) : tailPrice (law b) (kernel b) payoff 1 3 = 0 := by
  apply tail_eq_zero (market b)
  exact Filter.Eventually.of_forall fun ω ↦ by cases ω <;> norm_num [payoff]

-- With an empty put leg and only a zero-width call, the entire strip is in the tails.
example (b : Bool) : (Grid.mk [] [0]).Valid 2 0 ∧
    gridPrice (law b) (kernel b) payoff 2 ⟨[], [0]⟩ = 0 ∧
    tailPrice (law b) (kernel b) payoff 2 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> simp
  · simp [gridPrice, lowerSum]
  · rw [tailPrice, price]
    norm_num [payoff, max_def]

end GridTests
