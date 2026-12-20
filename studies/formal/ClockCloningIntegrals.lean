import Formal.ClockCloningJoint

/-!
The three average probabilities for arbitrary finite matrices. No covariance and no promise of uniform acceptance.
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

@[fun_prop] theorem test_continuous (j k : ZMod d) :
    Continuous (fun z => Complex.normSq (applyMap A (input d z) j k)) := by
  unfold applyMap input
  fun_prop

@[fun_prop] theorem accepted_continuous :
    Continuous (fun z => normOut A (input d z)) := by
  unfold normOut
  fun_prop

@[fun_prop] theorem first_continuous (k : ZMod d) :
    Continuous (fun z => Complex.normSq (firstAmp A z k)) := by
  simp only [first_poly,polynomial]
  fun_prop

@[fun_prop] theorem joint_continuous : Continuous (jointMass A) := by
  unfold jointMass
  simp only [both_poly,polynomial]
  fun_prop

theorem accepted_average :
    (∫ z, normOut A (input d z) ∂RingHaar.uniform) = (∑ i, column A i) / d := by
  unfold normOut
  rw [integrate_sum (fun k z => ∑ j, Complex.normSq (applyMap A (input d z) j k))
    (fun _ => by fun_prop)]
  simp only [fun k => integrate_sum _ (fun j => test_continuous A j k),output_average,← sum_div]
  rw [column_sum]
  where
    column_sum : (∑ i, column A i) = ∑ k, ∑ j, ∑ i, Complex.normSq (A i j k) := by
      unfold column
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_comm

theorem first_total :
    (∫ z, firstMass A z ∂RingHaar.uniform) = (∑ s, (packet A s).first) / (d:ℝ)^2 := by
  unfold firstMass weight
  rw [integrate_sum _ (first_continuous A)]
  simp only [first_average,← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun s _ => Equiv.sum_comp (Equiv.subRight (residue s))
    (fun q => Complex.normSq ((packet A s).total q))

theorem local_continuous : Continuous (firstMass A) := by
  unfold firstMass weight
  fun_prop

end ClockNetwork.Cloning
