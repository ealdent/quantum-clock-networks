import Formal.ClockLampFilterNoise

/-!
Squared lengths of the three chords depend only on
the sides of the closed phase triangle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampReturn LampDirection
open scoped ComplexConjugate
variable {α β : ℂ} {a h t : ℝ} {f : Bool}

theorem chord {w : ℂ} (h : Complex.normSq w = 1) :
    Complex.normSq (1-w) = 2 - 2*w.re := by
  rw [Complex.normSq_sub,Complex.normSq_one,h,one_mul,Complex.conj_re]
  ring

theorem chords (o : Setting α β) :
    x₀*y₀*Complex.normSq (1-α*conj β) = 1-2*z₀ ∧
    y₀*z₀*Complex.normSq (1-β) = 1-2*x₀ ∧
    x₀*z₀*Complex.normSq (1-conj α) = 1-2*y₀ := by
  have g : Complex.normSq (α*x₀) = x₀^2 := by
    rw [Complex.normSq_mul,o.first,one_mul,Complex.normSq_ofReal,pow_two]
  have j : Complex.normSq (β*y₀) = y₀^2 := by
    rw [Complex.normSq_mul,o.second,one_mul,Complex.normSq_ofReal,pow_two]
  obtain ⟨u,v,w⟩ := sides g j (LampLimit.cancel o)
  have r : Complex.normSq (α*conj β) = 1 := by
    rw [Complex.normSq_mul,Complex.normSq_conj,o.first,o.second,one_mul]
  rw [chord r,chord o.second,chord ((Complex.normSq_conj _).trans o.first),Complex.conj_re]
  have l : x₀+y₀+z₀ = 1 := by unfold z₀;ring
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im] at u v w ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination -u + (x₀+y₀-z₀+1)*l
  · linear_combination -w + (y₀+z₀-x₀+1)*l
  linear_combination -v + (x₀+z₀-y₀+1)*l

end ClockNetwork.LampFilter
