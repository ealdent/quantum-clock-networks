import Formal.ClockWitnessArrayEnergy

/-!
On equal clock readings the observer's physical time
measurement has a simple diagonal amplitude. The shift
of the third energy ladder contributes only a phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (C : Family (ZMod d) Y) (v : ZMod d → ℝ)
variable (t : ZMod d)
theorem tag_read :
    dot ((inverse C).vec t) (tags A B (array A B C v) t) =
      phase false (t*center d) * ↑((∑ i, v i)/(d:ℝ)) := by
  have h := congrFun (rewind (tags A B (array A B C v))) t
  rw [← h,recover,right_sum,sum_div,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [array_component,Selection.dot_scale_r,inverse_component]
  have l : four t (translate q) = four t q * phase false (t*center d) := by
    rw [four,translate,mul_add,phase_add,four,mul_assoc]
  rw [l,four_neg,Complex.ofReal_div,Complex.ofReal_natCast]
  have j : conj (four t q) * four t q = 1/(d:ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self,four_unit,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_natCast]
  linear_combination (norm := ring) (v q:ℂ) * phase false (t*center d) * j

theorem inverse_projection_mass (z : Y → ℂ) :
    weight ((inverse C).coefficients z) = weight (C.coefficients z) := by
  have h (i) : (inverse C).coefficients z i =
      ∑ k, four i k * C.coefficients z k := by
    change dot (expand C.vec (four (-i))) z = _
    simp only [left_sum,four_neg,starRingEnd_self_apply,Family.coefficients]
  simp only [weight,h]
  exact transformed (C.coefficients z)

theorem tag_span :
    weight ((inverse C).coefficients (tags A B (array A B C v) t)) =
      weight (tags A B (array A B C v) t) := by
  let w := tags A B (array A B C v)
  rw [inverse_projection_mass]
  have h : C.restPart (w t) = 0 := by
    funext y
    rw [Family.restPart,Pi.zero_apply,sub_eq_zero]
    have j := congrFun (rewind w) t
    rw [← j,recover]
    have a (i) : change w i = (v i:ℂ) • C.vec (translate i) := array_component ..
    simp only [expand,Family.coefficients,right_sum,a,Selection.dot_scale_r,
      C.orth,Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero,mul_one,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (f:=fun i j => (if i = translate j then _ else _))]
    simp [mul_assoc]
  have b := C.split (w t) (w t)
  rw [h,dot_self,dot_self,dot_self,← Complex.ofReal_sub,Complex.ofReal_inj] at b
  rw [show weight (0 : Y → ℂ) = 0 by simp [weight],eq_comm,sub_eq_zero] at b
  exact b.symm

theorem array_score :
    three A B (inverse C).detector (array A B C v) = (∑ i, v i)^2/(d:ℝ) := by
  rw [no_leak _ _ _ _ (array_pop ..),score]
  have h (i : ZMod d) :
      ((inverse C).detector.effect i (tags A B (array A B C v) i)
        (tags A B (array A B C v) i)).re = ((∑ j, v j)/(d:ℝ))^2 := by
    change ((inverse C).element i _ _).re = _
    rw [Family.element,dot_self,dot_self,tag_span,sub_self,zero_div,add_zero,← dual,
      ← Complex.normSq_eq_conj_mul_self,tag_read,map_mul,phase_unit,one_mul,Complex.ofReal_re,
      Complex.normSq_ofReal,sq]
  simp only [h,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have g : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

end ClockNetwork.Witness
