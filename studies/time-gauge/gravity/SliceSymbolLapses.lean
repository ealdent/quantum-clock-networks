import SliceSymbolNormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Seven fixed positive smooth lapse functions on the marked three-torus -/
noncomputable section
namespace ADM.Slice.Symbol

open scoped ContDiff
open Module

/-- Distinct after reducing all three real coordinates modulo 2π. -/
def Separated (x y : X) : Prop :=
  ∃ i : Fin 3, ¬ ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = x i - y i

/-- Along with the unit lapse these six fixed tests separate all torus pairs. -/
abbrev Channel := Fin 3 × Bool

def pulse (j : Channel) (x : X) : ℝ :=
  2 + if j.2 then Real.cos (x j.1) else Real.sin (x j.1)

theorem pulse_smooth (j : Channel) : ContDiff ℝ ∞ (pulse j) := by
  rcases j with ⟨i, _ | _⟩
  · exact contDiff_const.add (contDiff_apply ℝ ℝ i).sin
  · exact contDiff_const.add (contDiff_apply ℝ ℝ i).cos

theorem pulse_pos (j : Channel) (x : X) : 1 ≤ pulse j x := by
  unfold pulse
  split
  · linarith [Real.neg_one_le_cos (x j.1)]
  · linarith [Real.neg_one_le_sin (x j.1)]

theorem pulse_periodic (j : Channel) (x : X) (n : Fin 3 → ℤ) :
    pulse j (x + fun i => (n i : ℝ) * (2 * Real.pi)) = pulse j x := by
  simp only [pulse, Pi.add_apply, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem independent {x y : X} (hxy : Separated x y) :
    ∃ j : Channel, det 1 (pulse j) x y ≠ 0 := by
  obtain ⟨i, hi⟩ := hxy
  by_contra! hn
  have h (b : Bool) : pulse (i,b) y = pulse (i,b) x := by
    simpa [det, sub_eq_zero] using hn (i,b)
  have hc : Real.cos (y i) = Real.cos (x i) := by simpa [pulse] using h true
  have hs : Real.sin (y i) = Real.sin (x i) := by simpa [pulse] using h false
  apply hi
  rw [← Real.cos_eq_one_iff, Real.cos_sub, hc, hs]
  simpa only [sq, add_comm] using Real.sin_sq_add_cos_sq (x i)

variable {D E : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
variable {ev : D →ₗ[ℂ] E} {P Q H : End ℂ D} {K : Channel → End ℂ D} {A B : End ℂ E}

/-- Closure with six pairs, each consisting of the unit lapse and one fixed
positive pulse, already suffices. No closure between two pulses is used. -/
theorem finite_forces {h : ℝ} {x y : X} (hh : h ≠ 0) (hxy : Separated x y)
    (hH : Normal ev H P Q h 1 x y A B)
    (hK : ∀ i, Normal ev (K i) P Q h (pulse i) x y A B)
    (hHK : ∀ i, FirstOrder (br H (K i)) P Q) (hev : Function.Surjective ev) :
    A * B = B * A := by
  obtain ⟨i, hi⟩ := independent hxy
  exact forces hh hi hH (hK i) (hHK i) hev

#print axioms pulse_smooth
#print axioms pulse_periodic
#print axioms pulse_pos
#print axioms independent
#print axioms finite_forces
end ADM.Slice.Symbol
