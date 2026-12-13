import AssetPricing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Regression tests for the consumption floor. Check the open endpoint, a concrete
asymmetric economy, the zero-premium case, and the effect of a volatility limit
when the risk-free rate is fixed or allowed to vary.
-/

open MeasureTheory ProbabilityTheory AssetPricing
open AssetPricing.ConsumptionFloor

namespace FloorTests

/-- Every real payoff on the two states has a finite second moment. -/
private theorem two_state_lp {P : Measure Bool} [IsProbabilityMeasure P] (X : Bool → ℝ) :
    MemLp X 2 P := by
  apply MemLp.of_bound (measurable_of_finite X).aestronglyMeasurable
    (max ‖X false‖ ‖X true‖)
  exact Filter.Eventually.of_forall fun
    | false => le_max_left _ _
    | true => le_max_right _ _

-- The half-consumption example allows 5.5 but excludes the exact endpoint.
example : Attainable 1 5 (-Real.log 2) 1 (11 / 2) := by
  rw [half_consumption_iff (by norm_num), Real.lt_sqrt (by norm_num)]
  norm_num

example : ¬ Attainable 1 5 (-Real.log 2) 1 (Real.sqrt 31) := by
  rw [half_consumption_iff (Real.sqrt_pos.mpr (by norm_num))]
  exact lt_irrefl _

-- Check the pricing equations directly with probabilities 1/17 and 16/17.
-- The mean return is 8/5 and the standard deviation is 2/5.
example : Attainable (2 / 3) 1 (-Real.log 2) (3 / 2) (1 / 4) := by
  let m : Bool → ℝ := fun ω ↦ if ω then 4 / 3 else 5 / 8
  let R : Bool → ℝ := fun ω ↦ if ω then 0 else 17 / 10
  have hB : cap (2 / 3) 1 (-Real.log 2) = 4 / 3 := by
    rw [cap, neg_mul_neg, one_mul, Real.exp_log (by norm_num)]
    norm_num
  have hm : ∀ ω, 0 < m ω ∧ m ω ≤ cap (2 / 3) 1 (-Real.log 2) := by
    intro ω
    cases ω <;> norm_num [m, hB]
  obtain ⟨X, hx, he⟩ := growth_of_kernel (by norm_num) (by norm_num) hm
  refine ⟨RareDisaster.law 2, X, R, inferInstance, hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    cases ω <;> norm_num [R]
  · rw [he, RareDisaster.mean]
    norm_num [m]
  · rw [he, RareDisaster.mean]
    norm_num [m, R]
  · rw [RareDisaster.volatility]
    norm_num [R]
  · rw [RareDisaster.mean, RareDisaster.volatility]
    norm_num [R]

/-- The weak bound applies to all signed targets, including zero and negative ratios. -/
private theorem signed_bound {F S : ℝ} (hF : 0 < F) (hs : Attainable (1 / 2) 2 0 F S) :
    1 + S ^ 2 ≤ 1 / 2 * F := by
  obtain ⟨P, X, R, hP, hx, _, hf, hp, hv, hs⟩ := hs
  have h := (sharpe_of_floor (by norm_num) (by norm_num) hF (measurable_of_finite X)
    (Filter.Eventually.of_forall hx) (two_state_lp R) hp hf hv).1
  have ha := congrArg abs hs
  rw [abs_div, abs_of_pos hv] at ha
  rw [ha, sq_abs] at h
  simpa [cap] using h

-- At BF < 1 even a zero target fails.
example : ¬ Attainable (1 / 2) 2 0 1 0 := by
  intro hs
  have h := signed_bound zero_lt_one hs
  norm_num at h

-- At BF = 1 only a zero signed ratio is possible, even with a volatile return.
example (S : ℝ) : Attainable (1 / 2) 2 0 2 S ↔ S = 0 := by
  constructor
  · intro hs
    have h := signed_bound (by norm_num) hs
    norm_num at h
    exact h
  · rintro rfl
    let R : Bool → ℝ := fun ω ↦ if ω then 0 else 4
    refine ⟨RareDisaster.law 1, fun _ ↦ 0, R, inferInstance, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      cases ω <;> norm_num [R]
    · change (∫ _ : Bool, cap (1 / 2) 2 0 ∂RareDisaster.law 1) * 2 = 1
      rw [RareDisaster.mean]
      norm_num [cap]
    · change (∫ ω, cap (1 / 2) 2 0 * R ω ∂RareDisaster.law 1) = 1
      rw [RareDisaster.mean]
      norm_num [cap, R]
    · rw [RareDisaster.volatility]
      norm_num [R]
    · rw [RareDisaster.mean, RareDisaster.volatility]
      norm_num [R]

/-- With at most 2% log growth volatility the absolute ratio is at most 3.2 times F. -/
private theorem small_vol_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X R : Ω → ℝ} {F : ℝ} (hF : 0 < F)
    (hX : MemLp X 2 P) (hx : ∀ᵐ ω ∂P, -Real.log 2 ≤ X ω)
    (hvol : Real.sqrt (variance X P) ≤ 0.02) (hR : MemLp R 2 P)
    (hp : (∫ ω, cap 1 5 (X ω) * R ω ∂P) = 1)
    (hf : (∫ ω, cap 1 5 (X ω) ∂P) * F = 1) (hv : 0 < Real.sqrt (variance R P)) :
    |P[R] - F| / Real.sqrt (variance R P) ≤ F * 3.2 := by
  have hs := sharpe_le_growth_vol (β := 1) (γ := 5) (by norm_num) (by norm_num)
    hF hX hx hR hp hf hv
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ hF.le
  rw [cap, neg_mul_neg, Real.exp_ofNat_mul, Real.exp_log (by norm_num)]
  linarith

-- At unit gross rate the 2% volatility restriction rules out the 5.5 example above.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : Ω → ℝ} (hX : MemLp X 2 P) (hx : ∀ᵐ ω ∂P, -Real.log 2 ≤ X ω)
    (hvol : Real.sqrt (variance X P) ≤ 0.02) (hR : MemLp R 2 P)
    (hp : (∫ ω, cap 1 5 (X ω) * R ω ∂P) = 1)
    (hf : (∫ ω, cap 1 5 (X ω) ∂P) = 1) (hv : 0 < Real.sqrt (variance R P)) :
    |P[R] - 1| / Real.sqrt (variance R P) ≤ 3.2 := by
  simpa only [one_mul] using small_vol_bound zero_lt_one hX hx hvol hR hp
    (by rw [mul_one, hf]) hv

-- If the rate can vary, a ratio above six is feasible under the same volatility
-- restriction. The preceding estimate forces the gross rate above 15/8.
example : ∃ (P : Measure Bool) (X R : Bool → ℝ) (F : ℝ),
    IsProbabilityMeasure P ∧ 15 / 8 < F ∧ (∀ ω, -Real.log 2 ≤ X ω) ∧ (∀ ω, 0 ≤ R ω) ∧
    (∫ ω, cap 1 5 (X ω) ∂P) * F = 1 ∧ (∫ ω, cap 1 5 (X ω) * R ω ∂P) = 1 ∧
    0 < Real.sqrt (variance X P) ∧ Real.sqrt (variance X P) < 0.02 ∧
    0 < Real.sqrt (variance R P) ∧ 6 < (P[R] - F) / Real.sqrt (variance R P) := by
  obtain ⟨P, X, R, F, hP, hF, hx, hr, hf, hp, hX, he, hv, hs⟩ :=
    exists_high_sharpe (β := 1) (γ := 5) (ε := 0.02) (S := 6) (-Real.log 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, X, R, F, hP, ?_, hx, hr, hf, hp, hX, he, hv, hs⟩
  have h := small_vol_bound hF (two_state_lp X) (Filter.Eventually.of_forall hx) he.le
    (two_state_lp R) hp hf hv
  have hu := (div_le_div_of_nonneg_right (le_abs_self _) hv.le).trans h
  linarith only [hs.trans_le hu]

end FloorTests
