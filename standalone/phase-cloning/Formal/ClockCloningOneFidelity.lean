import Formal.ClockCloningRescale

/-!
The normalization changes acceptance without changing either conditional fidelity.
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

namespace Single
open Unique Operational

variable (b : Bool)

theorem first_amp (z : Circle) (k : ZMod d) :
    firstAmp (operator d a b ()) z k = scale d a * firstAmp (place d a b) z k := by
  simp only [firstAmp,apply_one,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm ..

theorem first_mass (h : 0 ≤ a) (z : Circle) :
    firstMass (operator d a b ()) z = gain d a * firstMass (place d a b) z := by
  simp only [firstMass,weight,first_amp,map_mul,scale_sq h,mul_sum]

theorem joint_mass (h : 0 ≤ a) (z : Circle) :
    jointMass (operator d a b ()) z = gain d a * jointMass (place d a b) z := by
  have u : bothAmp (operator d a b ()) z = scale d a * bothAmp (place d a b) z := by
    simp only [bothAmp,first_amp,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm ..
  rw [jointMass,u,map_mul,scale_sq h,jointMass]

theorem probability (h : 0 ≤ a) : acceptance (operator d a b) = rate d a := by
  simp only [acceptance,Fintype.sum_unique,flat b h]
  simp

theorem first (h : 0 ≤ a) : localFidelity (operator d a b) = accuracy d a := by
  simp only [localFidelity,Fintype.sum_unique,first_mass b h,integral_const_mul,
    first_total,recover_first,probability b h]
  rw [pair_value h,agreement_formula,← relate,gain,rate]
  have p := volume_pos (d:=d) h
  have c := peak_pos (d:=d) h
  have u := Ensemble.dp d
  have v := width_pos (d:=d) h
  field_simp

theorem joint (h : 0 ≤ a) : jointFidelity (operator d a b) = optimum d a := by
  simp only [jointFidelity,Fintype.sum_unique,joint_mass b h,integral_const_mul,
    joint_average,recover_joint,probability b h]
  rw [joint_value h,optimal_score h,value h,← relate,gain,rate]
  change _ = totalPrice d a / d * (totalPrice d a / _)
  have p := volume_pos (d:=d) h
  have c := peak_pos (d:=d) h
  have u := Ensemble.dp d
  have v := width_pos (d:=d) h
  field_simp

end Single

end ClockNetwork.Cloning
