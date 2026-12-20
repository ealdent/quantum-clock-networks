import Formal.ClockSpectrumComplete

/-!
Eliminate the five legal amplitudes without dividing by any diagonal
entry. The last cofactor column suffices unless the final amplitude
vanishes. Keep that exceptional branch explicitly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

def secular {R : Type} [CommRing R] (a b c d e : R) :=
  a*b*c*d*e - a*b*c - a*b*e - a*c*e - b*d*e + b - c*d*e + c

def rows (a b c d e x y z u v : ℂ) :=
  a*x+y+z=0 ∧ b*y+x+u=0 ∧ c*z+x+u=0 ∧ d*u+y+z+v=0 ∧ e*v+u=0

variable (a b c d e : ℂ)

theorem required (x y z u v : ℂ) (h : rows a b c d e x y z u v)
    (k : ¬ (x=0 ∧ y=0 ∧ z=0 ∧ u=0 ∧ v=0)) :
    secular a b c d e = 0 := by
  obtain ⟨i,j,p,q,r⟩ := h
  have t : secular a b c d e * v = 0 := by
    unfold secular
    linear_combination (-b-c)*i + a*c*j + a*b*p + (-a*b*c+b+c)*q +
      (a*b*c*d-a*b-a*c-b*d-c*d)*r
  rcases mul_eq_zero.mp t with g|g
  · exact g
  have m : u=0 := by simpa [g] using r
  have n : z = -y := by linear_combination q - d*m - g
  have w : x = -b*y := by linear_combination j - m
  have hy : y ≠ 0 := fun o => k ⟨by simp [w,o],o,by simp [n,o],m,g⟩
  have s : b+c = 0 := by
    apply (mul_eq_zero.mp (show (b+c)*y=0 by linear_combination j - p + c*n)).resolve_right hy
  have l : a*b = 0 := by
    apply (mul_eq_zero.mp (show a*b*y=0 by linear_combination a*w - i + n)).resolve_right hy
  unfold secular
  linear_combination (c*d*e-c)*l + (1-d*e-a*e)*s

theorem sufficient (h : secular a b c d e = 0) :
    ∃ (x y z u v : ℂ), rows a b c d e x y z u v ∧
      ¬ (x=0 ∧ y=0 ∧ z=0 ∧ u=0 ∧ v=0) := by
  by_cases g : -b-c=0 ∧ a*b=0
  · refine ⟨b,-1,1,0,0,⟨?_,?_,?_,?_,?_⟩,by simp⟩
    · simp [g.2]
    · ring
    · linear_combination -g.1
    · ring
    ring
  refine ⟨-b-c,a*c,a*b,-a*b*c+b+c,a*b*c*d-a*b-a*c-b*d-c*d,
    ⟨?_,?_,?_,?_,?_⟩,fun t => g ⟨t.1,t.2.2.1⟩⟩
  · ring
  · ring
  · ring
  · ring
  unfold secular at h
  linear_combination h

end ClockNetwork.Spectrum
