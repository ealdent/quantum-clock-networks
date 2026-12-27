import Formal.ClockExchangeReadMotion

/-!
Orient each exchange using the known spectrum and chosen
delay. Zero weights ignore diagonal and invisible pairs.
The rule has no dependence on the source matrix or origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def sign (x : ℝ) : ℝ := if x = 0 then 0 else if 0 < x then 1 else -1
def mark (H F : Z → ℝ) (s : ℝ) (p : Z × Z) :=
  if H p.1 = H p.2 then sign (sin (angle F s p.1 p.2)) else 0
def coeff (H F : Z → ℝ) (s : ℝ) (p : Z × Z) := -Complex.I * (mark H F s p:ℂ)

theorem sign_neg (x : ℝ) : sign (-x) = -sign x := by
  rcases lt_trichotomy x 0 with a|a|a
  · simp [sign,a.ne,a,a.not_gt]
  · simp [sign,a]
  simp [sign,a.ne',a,a.not_gt]

theorem square (x : ℝ) : |sign x| ≤ 1 := by
  unfold sign
  split_ifs <;> simp

theorem fold (x : ℝ) : sign x * x = |x| := by
  rcases lt_trichotomy x 0 with a|a|a
  · simp [sign,a.ne,a.not_gt,abs_of_neg a]
  · simp [a]
  simp [sign,a.ne',a,abs_of_pos a]

omit [Fintype Z] in
theorem symm (H F : Z → ℝ) (s : ℝ) (p : Z × Z) :
    conj (coeff H F s p.swap) = coeff H F s p := by
  have a : angle F s p.2 p.1 = -angle F s p.1 p.2 := by unfold angle;ring
  by_cases e : H p.1 = H p.2
  · simp [coeff,mark,a,e,sign_neg]
  simp [coeff,mark,e,Ne.symm e]

omit [Fintype Z] in
theorem limit (H F : Z → ℝ) (s : ℝ) (p : Z × Z) :
    ‖coeff H F s p‖ ≤ 1 := by
  rw [coeff,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mark]
  split
  · exact square _
  simp

end ClockNetwork.ExchangeRead
