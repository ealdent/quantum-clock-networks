import Formal.ClockDualToneRadius

/-!
Irrational ratios bring both detector phases arbitrarily
close to reflection, whatever the fixed calibration. This
uses independence of just the two angular frequencies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}

def Incommensurate (r : ℝ) := ∀ a : ℚ, r ≠ (a:ℝ)

theorem no_integer (h : Incommensurate r) {m n : ℤ} (a : (m:ℝ)*r = n) : m = 0 := by
  by_contra b
  have d : (m:ℝ) ≠ 0 := by exact_mod_cast b
  apply h (n/m)
  push_cast
  exact (eq_div_iff d).mpr ((mul_comm ..).trans a)

theorem independent (h : Incommensurate r) : Storage.Independent (speed r) := by
  intro c b j
  simp only [Fintype.sum_bool,speed,if_true,Bool.false_eq_true,if_false,mul_one] at b
  have l : c true = 0 := no_integer (n := -c false) h (by rw [Int.cast_neg]; linarith)
  rw [l,Int.cast_zero,zero_mul,zero_add] at b
  cases j
  · exact_mod_cast b
  exact l

theorem small (w t b : ℝ) :
    |sin (w*t+b)| ≤ ‖rotation w t - rotation (-b) 1‖ := by
  have z : rotation w t = rotation (w*t) 1 := by simp [rotation]
  have n : ‖rotation b 1 * (rotation w t - rotation (-b) 1)‖ =
      ‖rotation w t - rotation (-b) 1‖ := by rw [norm_mul,Density.mod_one,one_mul]
  rw [← n,z,mul_sub,
    ← Density.add,← Density.add,add_neg_cancel]
  simpa only [rotation,mul_one,Complex.sub_im,Complex.exp_ofReal_mul_I_im,sin_zero,
    sub_zero,add_comm b] using
    Complex.abs_im_le_norm (rotation (b+w*t) 1 - rotation 0 1)

theorem near (h : Incommensurate r) (β : ℝ) (d : 0 < ε) :
    ∃ x, sin (miss r β x) < ε := by
  obtain ⟨_,_,k⟩ := Density.uniform (independent h) d
  let z (j : Bool) := rotation (-(if j then β else 0)) 1
  obtain ⟨x,_,l⟩ := k z (fun _ => Density.mod_one _ _) 0
  obtain ⟨j,g⟩ := maximum r β x
  refine ⟨x,?_⟩
  rw [← g,value]
  exact (small _ _ _).trans_lt (l j)

end ClockNetwork.DualTone
