/-
Copyright (c) 2026 AssetPricing contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AssetPricing contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower sums on an irregular strike grid

Starting from `a`, sample a decreasing payoff at the right endpoint of each interval.
For a call payoff, subtracting the squared payoff at the final strike isolates the
discretization error from the part of the strike range beyond the grid.
-/

@[expose] public section

noncomputable section

namespace AssetPricing.StrikeGrid

/-- Right-endpoint sum on successive intervals of the given widths, starting at `a`.
It is a lower sum for a nonincreasing function and nonnegative widths. -/
def lowerSum (q : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, w :: ws => w * q (a + w) + lowerSum q (a + w) ws

/-- Nonnegative quotes and nonnegative widths give a nonnegative sum. -/
theorem lowerSum_nonneg {q : ℝ → ℝ} {ws : List ℝ} (a : ℝ) (hq : ∀ x, 0 ≤ q x)
    (hw : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ lowerSum q a ws := by
  induction ws generalizing a with
  | nil => simp [lowerSum]
  | cons w ws ih =>
    rw [lowerSum]
    exact add_nonneg (mul_nonneg (hw w List.mem_cons_self) (hq _))
      (ih (a + w) fun v hv ↦ hw v (List.mem_cons_of_mem _ hv))

/-- On one interval the error in twice the area is the squared drop in the call payoff.
The drop lies between zero and the interval width. -/
private theorem hinge_step (x a : ℝ) {w h : ℝ} (hw : 0 ≤ w ∧ w ≤ h) :
    0 ≤ max (x - a) 0 ^ 2 - 2 * (w * max (x - (a + w)) 0) - max (x - (a + w)) 0 ^ 2 ∧
    max (x - a) 0 ^ 2 - 2 * (w * max (x - (a + w)) 0) - max (x - (a + w)) 0 ^ 2 ≤
      h * (max (x - a) 0 - max (x - (a + w)) 0) := by
  have hs : max (x - a) 0 ^ 2 - 2 * (w * max (x - (a + w)) 0) - max (x - (a + w)) 0 ^ 2 =
      (max (x - a) 0 - max (x - (a + w)) 0) ^ 2 := by
    rcases le_total x (a + w) with hx | hx
    · rw [max_eq_right (sub_nonpos.mpr hx)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr ((le_add_of_nonneg_right hw.1).trans hx)),
        max_eq_left (sub_nonneg.mpr hx)]
      ring
  rw [hs]
  refine ⟨sq_nonneg _, ?_⟩
  rw [sq]
  apply mul_le_mul_of_nonneg_right
  · rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg (hw.1.trans hw.2) (le_max_right _ _))
    linarith only [hw.2, le_max_left (x - (a + w)) 0]
  · exact sub_nonneg.mpr (max_le_max_right _ (sub_le_sub_left (le_add_of_nonneg_right hw.1) x))

/-- The interval bounds telescope to the mesh bound times the total drop in payoff. -/
private theorem hinge_error_le_drop (x a : ℝ) {h : ℝ} {ws : List ℝ}
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ h) :
    0 ≤ max (x - a) 0 ^ 2 - 2 * lowerSum (fun k ↦ max (x - k) 0) a ws -
      max (x - (a + ws.sum)) 0 ^ 2 ∧
    max (x - a) 0 ^ 2 - 2 * lowerSum (fun k ↦ max (x - k) 0) a ws -
      max (x - (a + ws.sum)) 0 ^ 2 ≤ h * (max (x - a) 0 - max (x - (a + ws.sum)) 0) := by
  induction ws generalizing a with
  | nil => simp [lowerSum]
  | cons w ws ih =>
    have hs := hinge_step x a (hw w List.mem_cons_self)
    have ht := ih (a + w) fun v hv ↦ hw v (List.mem_cons_of_mem _ hv)
    rw [lowerSum, List.sum_cons, ← add_assoc a]
    constructor
    · linarith only [hs.1, ht.1]
    · linarith only [hs.2, ht.2]

/-- After removing the squared payoff beyond the final strike, the error in twice
the call area lies between zero and the mesh bound times the initial payoff. -/
theorem hinge_error (x a : ℝ) {h : ℝ} {ws : List ℝ} (hh : 0 ≤ h)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ h) :
    0 ≤ max (x - a) 0 ^ 2 - 2 * lowerSum (fun k ↦ max (x - k) 0) a ws -
      max (x - (a + ws.sum)) 0 ^ 2 ∧
    max (x - a) 0 ^ 2 - 2 * lowerSum (fun k ↦ max (x - k) 0) a ws -
      max (x - (a + ws.sum)) 0 ^ 2 ≤ h * max (x - a) 0 := by
  obtain ⟨hl, hu⟩ := hinge_error_le_drop x a hw
  exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (le_max_right _ _)) hh)⟩

end AssetPricing.StrikeGrid
