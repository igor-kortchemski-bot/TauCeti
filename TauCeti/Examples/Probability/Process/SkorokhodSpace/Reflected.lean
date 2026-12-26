/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected

/-!
# Examples: first passage below and reflection of the path `t ↦ -t`

For the descending path `t ↦ -t` of the half-line:

* its first-passage time strictly below the level `-a` is `max a 0` for every real `a`; in
  particular it is `0` for `a = -1`, since the path starts at `0 < 1`, and for `a = 0`, since
  `-t < 0` at every `t > 0`;
* its reflection at its running infimum is the zero function.
-/

public section

open TauCeti.Cadlag
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.CadlagReflected

/-- The path `t ↦ -t`. -/
noncomputable def descendingPath : Cadlag ℝ :=
  ofContinuous ⟨fun t : ℝ≥0 ↦ -(t : ℝ), by fun_prop⟩

@[simp] theorem descendingPath_apply (t : ℝ≥0) : descendingPath t = -(t : ℝ) := by
  simp [descendingPath]

/-- The running infimum of `t ↦ -t` at time `t` is `-t`. -/
theorem runningInf_descendingPath (t : ℝ≥0) : runningInf descendingPath t = -(t : ℝ) := by
  refine le_antisymm ?_ ?_
  · simpa only [descendingPath_apply] using
      (runningInf_le (x := descendingPath) (s := t) (t := t) le_rfl)
  · rw [le_runningInf_iff]
    intro s hs
    rw [descendingPath_apply]
    exact neg_le_neg (NNReal.coe_le_coe.2 hs)

/-- The reflected path of `t ↦ -t` vanishes at every time. -/
theorem reflected_descendingPath (t : ℝ≥0) : reflected descendingPath t = 0 := by
  rw [reflected_apply, runningInf_descendingPath, descendingPath_apply]
  ring

/-- The reflected path of `t ↦ -t` is the zero function. -/
theorem reflected_descendingPath_eq : reflected descendingPath = fun _ ↦ 0 :=
  funext reflected_descendingPath

/-- The first-passage time of `t ↦ -t` strictly below the level `-a` is `max a 0`, for every
real `a`. -/
theorem firstPassageBelow_descendingPath (a : ℝ) :
    firstPassageBelow a descendingPath = ENNReal.ofReal (max a 0) := by
  refine eq_of_forall_gt_iff fun τ ↦ ?_
  rw [firstPassageBelow_lt_iff]
  constructor
  · rintro ⟨t, htτ, hxt⟩
    rw [descendingPath_apply] at hxt
    have hat : a < (t : ℝ) := by linarith
    have hmax : max a 0 ≤ (t : ℝ) :=
      max_le (le_of_lt hat) (NNReal.coe_nonneg t)
    exact ((ENNReal.ofReal_le_coe).2 hmax).trans_lt htτ
  · intro h
    obtain ⟨t, hyt, htτ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
    have hmax : max a 0 < (t : ℝ) :=
      (ENNReal.ofReal_lt_coe_iff (le_max_right a 0)).1 hyt
    refine ⟨t, htτ, ?_⟩
    rw [descendingPath_apply]
    linarith [le_max_left a 0]

end TauCeti.Examples.CadlagReflected
