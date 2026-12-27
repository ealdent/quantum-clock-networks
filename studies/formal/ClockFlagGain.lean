import Formal.ClockFlagOptimum

/-!
An exact gain formula. For more than one possible input
the gain is strictly positive exactly when coherence survives
and the second setting is not uniform.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

variable (η b : ℝ)
theorem labels_only :
    optimum d 0 b = 1/d + b*((d:ℝ)-1)/(5*d) := by
  have w : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [optimum,ceiling,meanLength,length0,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,Real.sqrt_one]
  field_simp
  ring

theorem gain_formula :
    optimum d η b - optimum d 0 b =
      2*b*((d:ℝ)-1)*(length0 d η-1)/(5*(d:ℝ)^2) := by
  have w : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [labels_only,optimum,ceiling,meanLength]
  field_simp
  linear_combination b * length_sq d η

theorem improvement (hd : 2 ≤ d) (h : 0 ≤ b) (g : 0 ≤ η) :
    optimum d 0 b < optimum d η b ↔ 0 < b ∧ 0 < η := by
  have u : (1:ℝ) < d := by exact_mod_cast hd
  rw [← sub_pos,gain_formula]
  constructor
  · intro a
    constructor
    · exact lt_of_le_of_ne h (by rintro rfl;norm_num at a)
    · exact lt_of_le_of_ne g (by rintro rfl;norm_num [length0] at a)
  rintro ⟨p,q⟩
  have l : 0 < length0 d η - 1 := by
    have w : 0 < (d:ℝ)*η^2 := by positivity
    nlinarith [length_sq d η,length_pos d η]
  have r := sub_pos.mpr u
  positivity

theorem six_rates :
    optimum 6 0 1 = 1/3 ∧
    4247639617/10^10 < optimum 6 1 1 ∧ optimum 6 1 1 < 4247639618/10^10 := by
  have h := length_sq 6 1
  have p := length_pos 6 1
  norm_num at h
  have bounds : 26457513110/10^10 < length0 6 1 ∧ length0 6 1 < 26457513111/10^10 := by
    constructor <;> nlinarith
  rw [labels_only]
  norm_num [optimum,ceiling,meanLength]
  constructor <;> nlinarith [bounds.1,bounds.2]

end ClockNetwork.Flag
