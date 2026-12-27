import Formal.ClockCloningFirst

/-!
The joint test adds back the second output frequency. The remaining integer is the whole energy shift.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]
open MeasureTheory
open scoped RingHaar

variable (A : Matrix3 d)

theorem merge (s : Shift d) (k : ZMod d) (z : Circle) :
    conj (input d z k) * (amp d ^ 2 *
      ((packet A s).total (k-residue s) * mode (s.val-k.val) z)) =
      amp d ^ 3 * ((packet A s).total (k-residue s) * mode s.val z) := by
  rw [input,map_mul,amp_real,conjugate,neg_neg]
  have e : mode (k.val:ℤ) z * mode (s.val-k.val) z = mode s.val z := by
    rw [mode_mul,add_sub_cancel]
  rw [← e]
  ring

theorem both_poly (z : Circle) :
    bothAmp A z = amp d ^ 3 *
      polynomial (fun s : Shift d => s.val) (fun s => ∑ q, (packet A s).total q) z := by
  simp only [bothAmp,first_poly,polynomial,mul_sum,merge]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum,← sum_mul]
  have h : ∑ k, (packet A s).total (k-residue s) = ∑ q, (packet A s).total q :=
    Equiv.sum_comp (Equiv.subRight (residue s)) (packet A s).total
  rw [h]

theorem joint_average :
    (∫ z, jointMass A z ∂RingHaar.uniform) =
      (∑ s, (packet A s).joint) / (d:ℝ)^3 := by
  have p : Function.Injective (fun s : Shift d => s.val) := Subtype.val_injective
  simp only [jointMass,both_poly,average p,weight,Piece.joint]

end ClockNetwork.Cloning
