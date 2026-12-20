import Formal.ClockLampDirectionClock

/-!
Conjugation preserves the admissible dark preparation.
The three-frequency phase product certifies that the
conjugate is distinct.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampMirror
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
open LampDirection
variable {μ ν : ℂ} {u ε : ℝ} {f g : Bool}

theorem mirrored (o : Setting α β) : Setting (conj α) (conj β) := by
  refine ⟨by simpa using o.first,by simpa using o.second,?_⟩
  simpa using congrArg (conj : ℂ → ℂ) o.close

theorem distinct_phase (o : Setting α β) : α ≠ conj α := by
  intro h
  apply survives o
  rw [LampDirection.explicit o,sub_eq_zero.mpr h,mul_zero]

theorem real_part (o : Setting α β) :
    (x₀:ℂ)*z₀*(α+conj α) = (y₀:ℂ)^2 - x₀^2 - z₀^2 := by
  have r := cancel o
  have s := congrArg (conj : ℂ → ℂ) r
  simp only [map_add,map_mul,Complex.conj_ofReal,map_zero] at s
  have u := unit_pair o.first
  have v := unit_pair o.second
  linear_combination ((x₀:ℂ)*conj α + z₀)*r - (y₀:ℂ)*β*s - (x₀:ℂ)^2*u + (y₀:ℂ)^2*v

theorem unique_tail (o : Setting α β) (p : Setting α ν) : ν = β := by
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr short.2.2.1.ne' : (y₀:ℂ) ≠ 0)
  have j := LampLimit.cancel p
  have k := LampLimit.cancel o
  linear_combination j - k

theorem options (o : Setting α β) (p : Setting μ ν) :
    (μ = α ∧ ν = β) ∨ (μ = conj α ∧ ν = conj β) := by
  have x : (x₀:ℂ)*z₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr short.1.ne')
    (Complex.ofReal_ne_zero.mpr short.2.2.2.2.1.ne')
  have r := mul_left_cancel₀ x ((real_part p).trans (real_part o).symm)
  have s : (μ-α)*(μ-conj α) = 0 := by
    linear_combination μ * r - unit_pair p.first + unit_pair o.first
  rcases mul_eq_zero.mp s with g | g
  · have l := sub_eq_zero.mp g
    subst μ
    exact Or.inl ⟨rfl,unique_tail o p⟩
  have l := sub_eq_zero.mp g
  subst μ
  exact Or.inr ⟨rfl,unique_tail (mirrored o) p⟩

end ClockNetwork.LampMirror
