import Formal.ClockRegisterCopy

/-!
Copy the paired energy index instead of the time record.
Both sources still have sharp total energy. The copied
source loses all time correlation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (k t j : ZMod d)

theorem diagonal_projection :
    projectTest (shared A B) (lottery A B k) = (1/(d:ℝ))^2 := by
  change Complex.normSq (dot _ (fun x => amp d * ((togetherFamily A B).vec k x))) = _
  rw [scaled_dot,← dual,shared,Family.component,amp_real,map_mul,amp_unit,sq]

theorem energy_coordinates :
    expand (direct A).vec (fun i => conj (four i k)) = A.vec k := by
  funext x
  simp only [expand,direct,mul_sum]
  rw [sum_comm]
  have a (i : ZMod d) : (∑ t, conj (four t k) * four t i) = if k = i then 1 else 0 := by
    simp only [four_flip _ k,four_flip _ i]
    exact four_orth k i
  simp only [← mul_assoc,← sum_mul,a,ite_mul,one_mul,zero_mul]
  simp

theorem flat_effect :
    (direct A).detector.effect t (A.vec k) (A.vec k) = 1/(d:ℂ) := by
  rw [← energy_coordinates A k,Family.reads_expansion,starRingEnd_self_apply,
    Complex.mul_conj,four_unit,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]

theorem inverse_flat :
    (inverse B).detector.effect j (B.vec k) (B.vec k) = 1/(d:ℂ) := by
  have e : (inverse B).coefficients (B.vec k) = four k := by
    funext i; rw [Family.coefficients,inverse_component,four_flip]
  change (inverse B).element j _ _ = _
  rw [Family.element,e,four_orth,B.orth,if_pos rfl,sub_self,zero_div,add_zero,
    ← dual ((inverse B).vec j),inverse_component,mul_comm,Complex.mul_conj,four_unit,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one]

theorem individual (x y : X) :
    (direct A).detector.post t (Function.curry (lottery A B k)) x y =
    1/(d:ℂ)^2 * projector (B.vec k) (B.vec k) x y := by
  have h (z : X) : (fun a => lottery A B k (a,z)) =
      fun a => (amp d*B.vec k z)*A.vec k a := by
    funext a
    change amp d * (A.vec k a * B.vec k z) = _
    ring
  change (direct A).detector.effect t (fun a => lottery A B k (a,y))
    (fun a => lottery A B k (a,x)) = _
  rw [h,h,Meter.scaled,← Meter.adjoint,Meter.scaled,flat_effect,map_mul,map_mul,
    amp_real,map_div₀,map_natCast,map_one,projector]
  linear_combination (B.vec k x*conj (B.vec k y)/(d:ℂ))*amp_norm (d:=d)

theorem flat_table :
    ∑ k, (inverse B).detector.outcome j
      ((direct A).detector.post t (Function.curry (lottery A B k))) =
      1/(d:ℂ)^2 := by
  have h (i : ZMod d) :
      (direct A).detector.post t (Function.curry (lottery A B i)) =
      fun x y => (1/(d:ℂ)^2)*projector (B.vec i) (B.vec i) x y +
        0*projector (B.vec i) (B.vec i) x y := by
    funext x y; rw [individual,zero_mul,add_zero]
  simp only [h,Meter.outcome_linear,Meter.pure,inverse_flat]
  simp only [zero_mul,add_zero,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have e : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

end ClockNetwork.Register
