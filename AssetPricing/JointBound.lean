/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.FrontierRoot
public import AssetPricing.LogSecant
public import AssetPricing.KernelFrontier
public import AssetPricing.FrontierWitness

/-!
# The sharp Sharpe bound with a consumption floor and a volatility budget

Normalize the kernel to mean one and let D be its upper bound. For D > 1
and a positive budget, a maximizing two-state kernel uses D and the unique value
a in (0,1). The same economy maximizes the signed ratio with an exact
volatility constraint and with a volatility cap.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open AssetPricing.ConsumptionFloor

namespace AssetPricing.JointBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X R : Ω → ℝ} {β γ ℓ F D a ε : ℝ}

/-- The bound for arbitrary probability spaces applies even to signed payoffs.
The growth law need only satisfy the floor and the second moment constraint. -/
theorem joint_upper (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (he : D = F * cap β γ ℓ) (hD : 1 < D) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : frontier D a * logSlope D a = γ * ε)
    (hX : MemLp X 2 P) (hℓ : ∀ᵐ ω ∂P, ℓ ≤ X ω) (hv : Real.sqrt (variance X P) ≤ ε)
    (hR : MemLp R 2 P) (hprice : (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1)
    (hf : P[crraSDF β γ X] * F = 1) (hσ : 0 < Real.sqrt (variance R P)) :
    |P[R] - F| / Real.sqrt (variance R P) ≤ frontier D a := by
  obtain ⟨q, hq, hp⟩ := exists_log_minorant hD ha.1 ha.2
  refine sharpe_le_of_minorant hβ hγ hF he (logSlope_pos hD ha.1 ha.2) hq hp
    (frontier_pos hD ha.2).le ?_ hX hℓ ?_ hR hprice hf hσ
  · exact Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hD.le) (sub_nonneg.mpr ha.2.le))
  · rw [hroot]
    exact mul_le_mul_of_nonneg_left hv hγ.le

/-- The bond price alone rules out an upper bound below one for the normalized kernel. -/
theorem one_le_normalized_cap (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (hℓ : ∀ᵐ ω ∂P, ℓ ≤ X ω) (hf : P[crraSDF β γ X] * F = 1) :
    1 ≤ F * cap β γ ℓ := by
  have hm := Integrable.of_integral_ne_zero (left_ne_zero_of_mul_eq_one hf)
  have hle : P[crraSDF β γ X] ≤ cap β γ ℓ := by
    simpa using integral_mono_ae hm (integrable_const (cap β γ ℓ))
      (hℓ.mono fun _ hw ↦ (cap_bounds hβ hγ hw).2)
  exact hf.symm.trans_le ((mul_le_mul_of_nonneg_right hle hF.le).trans_eq (mul_comm _ _))

/-- If the kernel cap equals its mean, consumption growth must stay at the floor.
In particular no strictly positive volatility is feasible. -/
theorem unit_cap_forces_floor (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (hℓ : ∀ᵐ ω ∂P, ℓ ≤ X ω) (hf : P[crraSDF β γ X] * F = 1)
    (h : F * cap β γ ℓ = 1) :
    (∀ᵐ ω ∂P, X ω = ℓ) ∧ Real.sqrt (variance X P) = 0 := by
  have hm := Integrable.of_integral_ne_zero (left_ne_zero_of_mul_eq_one hf)
  have hmean : P[crraSDF β γ X] = cap β γ ℓ :=
    mul_right_cancel₀ hF.ne' (hf.trans (h.symm.trans (mul_comm _ _)))
  have he : crraSDF β γ X =ᵐ[P] fun _ ↦ cap β γ ℓ :=
    (integral_eq_iff_of_ae_le hm (integrable_const _)
      (hℓ.mono fun _ hw ↦ (cap_bounds hβ hγ hw).2)).mp (by simpa using hmean)
  have hx : X =ᵐ[P] fun _ ↦ ℓ := by
    filter_upwards [he] with ω hw
    apply mul_left_cancel₀ (neg_ne_zero.mpr hγ.ne')
    apply Real.exp_injective
    exact mul_left_cancel₀ hβ.ne' hw
  refine ⟨hx, ?_⟩
  rw [variance_congr hx, variance_eq_integral measurable_const.aemeasurable]
  simp

/-- A normalized cap of one or zero growth volatility forces a zero risk premium. -/
theorem boundary_premium (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (hX : MemLp X 2 P) (hℓ : ∀ᵐ ω ∂P, ℓ ≤ X ω) (hR : MemLp R 2 P)
    (hprice : (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1)
    (hf : P[crraSDF β γ X] * F = 1) (hσ : 0 < Real.sqrt (variance R P))
    (h : F * cap β γ ℓ = 1 ∨ Real.sqrt (variance X P) = 0) :
    P[R] = F := by
  have hz := h.elim (fun hd ↦ (unit_cap_forces_floor hβ hγ hF hℓ hf hd).2) id
  have hu := sharpe_le_growth_vol hβ hγ hF hX hℓ hR hprice hf hσ
  rw [hz, mul_zero, mul_zero, div_le_iff₀ hσ, zero_mul] at hu
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)

/-- Signed ratios over probability spaces whose growth volatility belongs to `V`.
The risky payoff can have either sign. The maximizing example is nonnegative. -/
def ratios (β γ ℓ F : ℝ) (V : Set ℝ) : Set ℝ :=
  {s | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X R : Ω → ℝ),
    IsProbabilityMeasure P ∧ MemLp X 2 P ∧ (∀ᵐ ω ∂P, ℓ ≤ X ω) ∧
    Real.sqrt (variance X P) ∈ V ∧ MemLp R 2 P ∧
    (∫ ω, crraSDF β γ X ω * R ω ∂P) = 1 ∧ P[crraSDF β γ X] * F = 1 ∧
    0 < Real.sqrt (variance R P) ∧ (P[R] - F) / Real.sqrt (variance R P) = s}

/-- The two-point witness has all second moments. -/
private theorem bool_memLp (P : Measure Bool) [IsProbabilityMeasure P] (X : Bool → ℝ) :
    MemLp X 2 P := by
  apply MemLp.of_bound (measurable_of_finite X).aestronglyMeasurable (max ‖X false‖ ‖X true‖)
  exact Filter.Eventually.of_forall fun
    | false => le_max_left _ _
    | true => le_max_right _ _

/-- With a unit normalized cap, every admissible volatility set excluding
zero has an empty set of returns, even if signed payoffs are permitted. -/
theorem no_ratios_of_unit_cap (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (h : F * cap β γ ℓ = 1) {V : Set ℝ} (hv : 0 ∉ V) :
    ratios β γ ℓ F V = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro s ⟨Ω, inst, P, X, R, hP, _, hℓ, hmem, _, _, hf, _⟩
  exact hv ((unit_cap_forces_floor hβ hγ hF hℓ hf h).2 ▸ hmem)

/-- Constant consumption growth prices a volatile nonnegative return with zero premium.
This also proves feasibility at the boundary of the cap or volatility constraint. -/
theorem zero_mem_ratios (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (hD : 1 ≤ F * cap β γ ℓ) {V : Set ℝ} (hv : 0 ∈ V) :
    0 ∈ ratios β γ ℓ F V := by
  -- Invert a constant kernel on a singleton, then use that growth in both states.
  have hm : ∀ _ : Unit, 0 < 1 / F ∧ 1 / F ≤ cap β γ ℓ :=
    fun _ ↦ ⟨one_div_pos.mpr hF, (div_le_iff₀ hF).mpr (by rwa [mul_comm])⟩
  obtain ⟨Y, hy, hk⟩ := growth_of_kernel (m := fun _ : Unit ↦ 1 / F) hβ hγ hm
  let X := fun _ : Bool ↦ Y ()
  let R := fun ω : Bool ↦ if ω then 0 else 2 * F
  have hc (ω : Bool) : crraSDF β γ X ω = 1 / F := congrFun hk ()
  have hσ : Real.sqrt (variance R (RareDisaster.law 1)) = F := by
    rw [RareDisaster.volatility]
    norm_num [R, abs_of_pos hF]
  refine ⟨Bool, inferInstance, RareDisaster.law 1, X, R, inferInstance, bool_memLp _ _,
    Filter.Eventually.of_forall (fun _ ↦ hy ()), ?_, bool_memLp _ _, ?_, ?_,
    hF.trans_eq hσ.symm, ?_⟩
  · simpa [RareDisaster.volatility, X] using hv
  · rw [RareDisaster.mean, hc, hc]
    norm_num [R]
    field_simp
  · simp_rw [hc]
    rw [integral_const, probReal_univ, one_smul, div_mul_cancel₀ _ hF.ne']
  · rw [RareDisaster.mean, hσ]
    have hmean : (R true + 1 ^ 4 * R false) / (1 + 1 ^ 4) = F := by
      norm_num [R]
    rw [hmean, sub_self, zero_div]

/-- At either boundary the maximum under a nonnegative volatility budget is zero. -/
theorem boundary_maximum (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (hD : 1 ≤ F * cap β γ ℓ) {V : Set ℝ} (hv : 0 ∈ V)
    (h : F * cap β γ ℓ = 1 ∨ V ⊆ Set.Iic 0) :
    IsGreatest (ratios β γ ℓ F V) 0 := by
  refine ⟨zero_mem_ratios hβ hγ hF hD hv, ?_⟩
  rintro s ⟨Ω, inst, P, X, R, hP, hX, hℓ, hmem, hR, hp, hf, hσ, rfl⟩
  have he := boundary_premium hβ hγ hF hX hℓ hR hp hf hσ
    (h.imp_right fun hz ↦ le_antisymm (hz hmem) (Real.sqrt_nonneg _))
  simp [he]

/-- The frontier value is a maximum whenever the volatility set has largest element
`ε`. A single two-state economy attains it with exactly that volatility. -/
theorem frontier_isGreatest (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F)
    (he : D = F * cap β γ ℓ) (hD : 1 < D) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : frontier D a * logSlope D a = γ * ε)
    {V : Set ℝ} (hV : IsGreatest V ε) :
    IsGreatest (ratios β γ ℓ F V) (frontier D a) := by
  constructor
  · obtain ⟨P, X, R, hP, hx, _, hf, hp, hσ, hs, hv, _, _⟩ :=
      exists_witness hβ hγ hF he hD ha.1 ha.2
    have hvol : Real.sqrt (variance X P) = ε := mul_left_cancel₀ hγ.ne' (hv.trans hroot)
    refine ⟨Bool, inferInstance, P, X, R, hP, bool_memLp P X,
      Filter.Eventually.of_forall hx, ?_, bool_memLp P R, hp, hf, hσ, hs⟩
    rw [hvol]
    exact hV.1
  · rintro s ⟨Ω, inst, P, X, R, hP, hX, hℓ, hv, hR, hp, hf, hσ, rfl⟩
    exact (div_le_div_of_nonneg_right (le_abs_self _) hσ.le).trans
      (joint_upper hβ hγ hF he hD ha hroot hX hℓ (hV.2 hv) hR hp hf hσ)

/-- A unique lower kernel value determines the exact maximum under a volatility
cap and also when the volatility is fixed at that cap. -/
theorem sharp_joint_bound (hβ : 0 < β) (hγ : 0 < γ) (hF : 0 < F) (hε : 0 < ε)
    (he : D = F * cap β γ ℓ) (hD : 1 < D) :
    ∃! a : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧ frontier D a * logSlope D a = γ * ε ∧
      IsGreatest (ratios β γ ℓ F (Set.Iic ε)) (frontier D a) ∧
      IsGreatest (ratios β γ ℓ F {ε}) (frontier D a) := by
  obtain ⟨a, ⟨ha, hroot⟩, hu⟩ := existsUnique_root hD (mul_pos hγ hε)
  refine ⟨a, ⟨ha, hroot, ?_, ?_⟩, ?_⟩
  · exact frontier_isGreatest hβ hγ hF he hD ha hroot isGreatest_Iic
  · exact frontier_isGreatest hβ hγ hF he hD ha hroot isGreatest_singleton
  · exact fun b hb ↦ hu b ⟨hb.1, hb.2.1⟩

end AssetPricing.JointBound
