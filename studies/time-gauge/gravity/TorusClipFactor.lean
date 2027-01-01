import TorusClipDomain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth radial saturation with an exact inner ball and an outer plateau -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

def denominator (x : ℝ) := 1 + (4*x-1) * Real.smoothTransition (4*x-1)

def factor (x : ℝ) := (Real.sqrt (denominator x))⁻¹

theorem inner {x : ℝ} (h : x ≤ 1/4) : factor x = 1 := by
  simp [factor,denominator,Real.smoothTransition.zero_of_nonpos (show 4*x-1 ≤ 0 by linarith)]

theorem outer {x : ℝ} (h : 1/2 ≤ x) : denominator x = 4*x := by
  rw [denominator,Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem one_le (x : ℝ) : 1 ≤ denominator x := by
  by_cases h : 4*x-1 ≤ 0
  · simp [denominator,Real.smoothTransition.zero_of_nonpos h]
  exact le_add_of_nonneg_right (mul_nonneg (le_of_not_ge h) (Real.smoothTransition.nonneg _))

theorem denom_pos (x : ℝ) : 0 < denominator x := zero_lt_one.trans_le (one_le x)

theorem factor_pos (x : ℝ) : 0 < factor x := inv_pos.mpr (Real.sqrt_pos.mpr (denom_pos x))

theorem factor_le (x : ℝ) : factor x ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (one_le x))

theorem factor_smooth : ContDiff ℝ ∞ factor := by
  have h : ContDiff ℝ ∞ denominator :=
    contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  exact (h.sqrt (fun x => (denom_pos x).ne')).inv fun x => (Real.sqrt_pos.mpr (denom_pos x)).ne'

#print axioms factor_smooth
#print axioms factor_le

end ADM.Quantum.TorusAtlas.Clip
