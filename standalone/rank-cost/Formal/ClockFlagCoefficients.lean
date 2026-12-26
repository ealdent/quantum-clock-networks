import Formal.ClockFlagBound

/-!
Correct each sharp written label by subtracting an equal
amount from every label and adding an idle component. These
two real coefficients make the rotated d vectors orthogonal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

variable (d : ℕ) (η : ℝ)
def tilt := η / length0 d η
def cut := (1 - (length0 d η)⁻¹) / d

variable [NeZero d]
theorem balance :
    tilt d η ^ 2 + d*cut d η ^ 2 = 2*cut d η := by
  have g := (length_pos d η).ne'
  have w : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [tilt,cut]
  field_simp
  linarith only [length_sq d η]

theorem align :
    tilt d η * η + 1 - cut d η = meanLength d η := by
  have g := (length_pos d η).ne'
  have w : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [tilt,cut,meanLength]
  field_simp
  linarith only [length_sq d η]

variable {d : ℕ} [NeZero d]
def constant (a : ℝ) : Source d := fun _ => a
def sharp (i : ZMod d) := Meter.ket i - constant (cut d η)
def rotated (i : ZMod d) := packet (tilt d η) (sharp η i)

open scoped ComplexConjugate

theorem overlap (i j : ZMod d) :
    dot (sharp η i) (sharp η j) =
      (if i=j then 1 else 0) - 2*(cut d η:ℂ) + (d:ℂ)*(cut d η:ℂ)^2 := by
  have k (a : ℝ) : dot (constant (d:=d) a) (constant a) = (d:ℂ)*(a:ℂ)^2 := by
    simp [dot,constant,ZMod.card,pow_two]
  rw [sharp,sharp,Selection.dot_sub_r,Selection.dot_sub_l,Selection.dot_sub_l,
    k,basis_dot,basis_dot,← dual (Meter.ket j) (constant (cut d η)),basis_dot]
  simp only [constant,Complex.conj_ofReal,Meter.ket,eq_comm]
  ring

end ClockNetwork.Flag
