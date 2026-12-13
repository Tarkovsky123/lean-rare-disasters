/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import AssetPricing.StrikeGrid
public import AssetPricing.OptionTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservative finite-strike SVIX

Each put or call is sampled at the endpoint farther from the forward. The
portfolio price is a lower bound even on an irregular grid. The two pricing
equations control the discretization error independently of the two tails.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open AssetPricing.StrikeGrid

namespace AssetPricing.Martin

/-- Successive strike spacings, moving outward from the forward on each side. -/
structure Grid where
  /-- Put intervals in order of decreasing strike. -/
  puts : List ℝ
  /-- Call intervals in order of increasing strike. -/
  calls : List ℝ

/-- Both grids have mesh at most `h`, and the lowest strike is nonnegative. -/
structure Grid.Valid (g : Grid) (F h : ℝ) : Prop where
  /-- The mesh bound also applies to empty grids. -/
  mesh_nonneg : 0 ≤ h
  /-- Width bounds for puts. -/
  put_widths : ∀ w ∈ g.puts, 0 ≤ w ∧ w ≤ h
  /-- Width bounds for calls. -/
  call_widths : ∀ w ∈ g.calls, 0 ≤ w ∧ w ≤ h
  /-- The put grid stays in the domain of the strike integral. -/
  left : 0 ≤ F - g.puts.sum

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Twice the sum of the width-weighted quotes at the outer endpoints. -/
def gridPrice (P : Measure Ω) (m R : Ω → ℝ) (F : ℝ) (g : Grid) : ℝ :=
  2 * (lowerSum (fun d ↦ putPrice P m R (F - d)) 0 g.puts +
    lowerSum (fun d ↦ callPrice P m R (F + d)) 0 g.calls)

/-- The terminal payoff of the same portfolio, as a function of the return. -/
def gridPayoff (r F : ℝ) (g : Grid) : ℝ :=
  2 * (lowerSum (fun d ↦ max (F - r - d) 0) 0 g.puts +
    lowerSum (fun d ↦ max (r - F - d) 0) 0 g.calls)

variable {P : Measure Ω} {m R : Ω → ℝ} {F h τ : ℝ} {g : Grid}

/-- Pricing commutes with the finite sum on either side of the forward. -/
private theorem price_leg {x : Ω → ℝ} (hx : Integrable (fun ω ↦ m ω * x ω) P)
    (hm : Integrable m P) (hm₀ : ∀ᵐ ω ∂P, 0 ≤ m ω) (a : ℝ) (ws : List ℝ) :
    Integrable (fun ω ↦ m ω * lowerSum (fun d ↦ max (x ω - d) 0) a ws) P ∧
    lowerSum (fun d ↦ ∫ ω, m ω * max (x ω - d) 0 ∂P) a ws =
      ∫ ω, m ω * lowerSum (fun d ↦ max (x ω - d) 0) a ws ∂P := by
  induction ws generalizing a with
  | nil => simp [lowerSum]
  | cons w ws ih =>
    have hw : Integrable (fun ω ↦ m ω * max (x ω - (a + w)) 0) P := by
      refine (hx.sub' (hm.mul_const (a + w))).pos_part.congr ?_
      filter_upwards [hm₀] with ω hω
      rw [mul_max_of_nonneg _ _ hω, mul_zero, mul_sub]
    obtain ⟨hi, he⟩ := ih (a + w)
    have heq : (fun ω ↦ m ω * lowerSum (fun d ↦ max (x ω - d) 0) a (w :: ws)) =
        fun ω ↦ w * (m ω * max (x ω - (a + w)) 0) +
          m ω * lowerSum (fun d ↦ max (x ω - d) 0) (a + w) ws := by
      funext ω
      rw [lowerSum, mul_add, mul_left_comm]
    rw [heq]
    refine ⟨(hw.const_mul w).add hi, ?_⟩
    rw [lowerSum, he, integral_add (hw.const_mul w) hi, integral_const_mul]

/-- The finite quote sum equals the price of its payoff for any list of spacings. -/
theorem grid_replication (M : PricedMarket P m R F) (g : Grid) :
    Integrable (fun ω ↦ m ω * gridPayoff (R ω) F g) P ∧
    gridPrice P m R F g = ∫ ω, m ω * gridPayoff (R ω) F g ∂P := by
  have hm : Integrable m P := Integrable.of_integral_ne_zero (left_ne_zero_of_mul_eq_one M.bond)
  have hmR : Integrable (m * R) P := Integrable.of_integral_ne_zero (ne_zero_of_eq_one M.asset)
  have hp : Integrable (fun ω ↦ m ω * (F - R ω)) P := by
    simp only [mul_sub]
    exact (hm.mul_const F).sub' hmR
  have hc : Integrable (fun ω ↦ m ω * (R ω - F)) P := by
    simp only [mul_sub]
    exact hmR.sub' (hm.mul_const F)
  obtain ⟨ip, ep⟩ := price_leg (x := fun ω ↦ F - R ω) hp hm M.kernel_nonneg 0 g.puts
  obtain ⟨ic, ec⟩ := price_leg (x := fun ω ↦ R ω - F) hc hm M.kernel_nonneg 0 g.calls
  have heq : (fun ω ↦ m ω * gridPayoff (R ω) F g) =
      fun ω ↦ 2 * (m ω * lowerSum (fun d ↦ max (F - R ω - d) 0) 0 g.puts +
        m ω * lowerSum (fun d ↦ max (R ω - F - d) 0) 0 g.calls) := by
    funext ω
    rw [gridPayoff, mul_left_comm, mul_add (m ω)]
  rw [heq]
  refine ⟨(ip.add ic).const_mul 2, ?_⟩
  have he₁ (d r : ℝ) : F - d - r = F - r - d := by ring
  have he₂ (d r : ℝ) : r - (F + d) = r - F - d := by ring
  rw [gridPrice, integral_const_mul, integral_add ip ic, ← ep, ← ec]
  congr 2
  · apply congrArg (fun q ↦ lowerSum q 0 g.puts)
    funext d
    simp only [putPrice, he₁ d]
  · apply congrArg (fun q ↦ lowerSum q 0 g.calls)
    funext d
    simp only [callPrice, he₂ d]

/-- Both one-sided discretization errors are nonnegative. Their sum is bounded
by the mesh times the sum of the underlying and the forward. -/
theorem grid_payoff_error (hg : g.Valid F h) (hF : 0 ≤ F) {r : ℝ} (hr : 0 ≤ r) :
    let t := max (F - g.puts.sum - r) 0 ^ 2 + max (r - (F + g.calls.sum)) 0 ^ 2
    0 ≤ (r - F) ^ 2 - gridPayoff r F g - t ∧
    (r - F) ^ 2 - gridPayoff r F g - t ≤ h * (r + F) := by
  have hp := hinge_error (F - r) 0 hg.mesh_nonneg hg.put_widths
  have hc := hinge_error (r - F) 0 hg.mesh_nonneg hg.call_widths
  simp only [zero_add, sub_zero, show F - r - g.puts.sum = F - g.puts.sum - r by ring] at hp
  simp only [zero_add, sub_zero, show r - F - g.calls.sum = r - (F + g.calls.sum) by ring] at hc
  have hs : (r - F) ^ 2 = max (r - F) 0 ^ 2 + max (F - r) 0 ^ 2 := by
    rcases le_total r F with h' | h'
    · rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h'), max_eq_right (sub_nonpos.mpr h')]
      ring
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (max_le (sub_le_self r hF) hr) (max_le (sub_le_self F hr) hF)) hg.mesh_nonneg
  dsimp only [gridPayoff]
  constructor
  · linarith only [hs, hp.1, hc.1]
  · linarith only [hs, hp.2, hc.2, hh]

variable [IsProbabilityMeasure P]

/-- After subtracting the exact tail price, twice the mesh bounds the remaining
error in the nonannualized option strip. No sign condition on covariance is needed. -/
theorem grid_error (M : PricedMarket P m R F) (ht : 0 < τ) (hg : g.Valid F h) :
    let T := tailPrice P m R (F - g.puts.sum) (F + g.calls.sum)
    0 ≤ τ * F * svixSq P m R F τ - gridPrice P m R F g - T ∧
    τ * F * svixSq P m R F τ - gridPrice P m R F g - T ≤ 2 * h := by
  have hm : Integrable m P := Integrable.of_integral_ne_zero (left_ne_zero_of_mul_eq_one M.bond)
  have hmR : Integrable (m * R) P := Integrable.of_integral_ne_zero (ne_zero_of_eq_one M.asset)
  have hsum : Integrable (fun ω ↦ (m * R) ω + m ω * F) P := hmR.add (hm.mul_const F)
  have hd := (discounted_square M.second M.asset M.bond).1
  obtain ⟨hi, he⟩ := grid_replication M g
  have hU := add_pos_of_pos_of_nonneg M.rate_pos
    (List.sum_nonneg fun w hw ↦ (hg.call_widths w hw).1)
  have htail := tail_integrable M hg.left hU
  dsimp only
  rw [svix_replication M ht, he, tailPrice, ← integral_sub hd hi,
    ← integral_sub (hd.sub' hi) htail]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [M.kernel_nonneg, M.return_nonneg] with ω hm₀ hr
    simp only [Pi.zero_apply]
    linarith only [mul_nonneg hm₀ (grid_payoff_error hg M.rate_pos.le hr).1]
  · refine le_trans (integral_mono_ae ((hd.sub' hi).sub' htail)
      (hsum.const_mul h) ?_) ?_
    · filter_upwards [M.kernel_nonneg, M.return_nonneg] with ω hm₀ hr
      simp only [Pi.mul_apply]
      linarith only [mul_le_mul_of_nonneg_left (grid_payoff_error hg M.rate_pos.le hr).2 hm₀]
    · rw [integral_const_mul, integral_add hmR (hm.mul_const F), integral_mul_const,
        M.asset, M.bond]
      exact le_of_eq (by ring)

/-- The annualized finite portfolio is a nonnegative lower bound for the SVIX
term and therefore, under NCC, for the annualized equity premium. -/
theorem grid_lower_bound (M : PricedMarket P m R F) (ht : 0 < τ) (hg : g.Valid F h)
    (hNCC : covariance (m * R) R P ≤ 0) :
    0 ≤ gridPrice P m R F g / τ ∧
    gridPrice P m R F g / τ ≤ F * svixSq P m R F τ ∧
    F * svixSq P m R F τ ≤ (P[R] - F) / τ := by
  refine ⟨div_nonneg ?_ ht.le, (div_le_iff₀ ht).mpr ?_, svix_lower_bound M ht hNCC⟩
  · unfold gridPrice
    refine mul_nonneg (by norm_num) (add_nonneg
      (lowerSum_nonneg 0 ?_ fun w hw ↦ (hg.put_widths w hw).1)
      (lowerSum_nonneg 0 ?_ fun w hw ↦ (hg.call_widths w hw).1))
    all_goals
      intro d
      exact integral_nonneg_of_ae
        (M.kernel_nonneg.mono fun ω hm ↦ mul_nonneg hm (le_max_right _ _))
  · have htail : 0 ≤ tailPrice P m R (F - g.puts.sum) (F + g.calls.sum) :=
      integral_nonneg_of_ae (M.kernel_nonneg.mono fun ω hm ↦
        mul_nonneg hm (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    linarith only [htail, (grid_error M ht hg).1]

end AssetPricing.Martin
