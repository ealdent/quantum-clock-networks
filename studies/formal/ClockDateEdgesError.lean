import Formal.ClockDateEdgesParameters

/-!
The total conditional error has a closed form. Normalization turns it into a variance of two amplitudes, and their squared difference recovers the prescribed projector overlap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

theorem variance (n : ℕ) (a : Amplitudes (n+1) u v) :
    ((n:ℝ)+1)*cost (n+1) u v = n*(u-v)^2 := by
  have e := a.norm
  rw [avg,Nat.cast_add,Nat.cast_one] at e
  field_simp at e
  rw [cost,avg,Nat.cast_add,Nat.cast_one]
  field_simp
  linear_combination -((n:ℝ)+1)*e

theorem arithmetic (p : 0 < n) (a : -1 ≤ x) (b : x < n) :
    ((n:ℝ)+1-1)*((small n x)^2)^2 + ((special n x)^2)^2 - ((n:ℝ)+1) = x^2 := by
  obtain ⟨_,_,g,h⟩ := weights p a b
  rw [g,h,add_sub_cancel_right]
  field_simp
  linear_combination square_swing p x

theorem price (p : 0 < n) (a : -1 ≤ x) (b : x < n) :
    cost (n+1) (small n x) (special n x) = result n x := by
  obtain ⟨r,s,g,h⟩ := weights p a b
  have t := variance n (amplitudes p a b).1
  have k := sq_pos_of_pos (add_pos r s)
  rw [result,eq_div_iff k.ne']
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  rw [← mul_assoc,t,mul_assoc,← mul_pow,mul_comm (small n x - _),← sq_sub_sq,g,h]
  field_simp
  linear_combination ((n:ℝ)+1)*square_swing p x

end ClockNetwork.DateEdges
