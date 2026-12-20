import Formal.ClockCloningUnique

/-!
Test equality of successful maps on input matrix units. Two output pairs already detect the need for more than one Kraus operator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

variable {F : J → Matrix3 d}

theorem matrix_unit (i j k m u v : ZMod d) :
    output F (fun r s => if r = i ∧ s = m then 1 else 0) j k u v =
      choi F i j k m u v := by
  rw [via_choi]
  simp [ite_and]

theorem same_choi {L : Type} [Fintype L] (A : L → Matrix3 d) :
    output F = output A ↔ choi F = choi A := by
  constructor
  · intro e
    funext i j k m u v
    rw [← matrix_unit,← matrix_unit,e]
  intro e
  funext ρ j k u v
  rw [via_choi,via_choi,e]

theorem nonempty (h : 0 ≤ a) (g : Optimal F a) (b : Bool) :
    0 < power F a (shiftAt d b) := by
  rw [fixed h g]
  apply div_pos _ (peak_pos h)
  cases b <;> unfold multiplicity <;> split_ifs <;> norm_num <;> contradiction

theorem occupied (h : 0 ≤ a) (g : Optimal F a) (b : Bool) :
    choi F 0 0 (tag d b) 0 0 (tag d b) ≠ 0 := by
  rw [factorization h (on_line h g)]
  change coefficients F a (shiftAt d b) (shiftAt d b) * _ ≠ 0
  rw [diagonal h g,← fixed h g]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (nonempty h g b).ne')
    (Complex.ofReal_ne_zero.mpr (mul_pos (entry_pos h _) (entry_pos h _)).ne')

theorem one_only (h : 0 ≤ a) (g : Optimal F a) (A : Unit → Matrix3 d)
    (v : output F = output A) : center d = upper d := by
  have eq := (same_choi A).mp v
  have active (b : Bool) : A () 0 0 (tag d b) ≠ 0 := by
    have l := occupied h g b
    rw [eq] at l
    intro y
    exact l (by simp [choi,y])
  by_contra n
  have y : choi F 0 0 (tag d false) 0 0 (tag d true) = 0 := by
    rw [factorization h (on_line h g)]
    change coefficients F a (shiftAt d false) (shiftAt d true) * _ = 0
    rw [independent h g n,zero_mul]
  rw [eq] at y
  simp only [choi,Fintype.sum_unique] at y
  exact mul_ne_zero (active false) (by simpa using active true) y

end Unique

end ClockNetwork.Cloning
