import Formal.ClockCloningAppend

/-!
Operational optimum for the exposed points, with constant success attained and a converse covering arbitrary phase-dependent acceptance.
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

namespace Operational

def Best (d : ℕ) [NeZero d] (s t p : ℝ) : Prop :=
  (∃ F : Bool → Matrix3 d, Contractive F ∧ 0 < acceptance F ∧
    s ≤ localFidelity F ∧ jointFidelity F = t ∧ acceptance F = p ∧
      ∀ z, ∑ r, normOut (F r) (input d z) = p) ∧
  ∀ (J : Type) [Fintype J] (F : J → Matrix3 d), Contractive F → 0 < acceptance F →
    s ≤ localFidelity F → jointFidelity F ≤ t ∧ (t ≤ jointFidelity F → acceptance F ≤ p)

theorem placed_local (h : 0 ≤ a) : localFidelity (place d a) = accuracy d a := by
  rw [local_eq,Ensemble.localScore,recover_amount,Ensemble.single,Fintype.sum_prod_type]
  simp only [pieces,recover_first]
  exact pair_score h

theorem placed_joint (h : 0 ≤ a) : jointFidelity (place d a) = optimum d a := by
  rw [joint_eq,Ensemble.jointScore,recover_amount,Ensemble.both,Fintype.sum_prod_type]
  simp only [pieces,recover_joint]
  exact both_score h

theorem placed_acceptance (h : 0 ≤ a) : acceptance (place d a) = Cloning.success d a := by
  rw [acceptance_eq,Ensemble.probability,recover_amount,size_formula h,Cloning.success]

theorem best (d : ℕ) [NeZero d] (h : 0 ≤ a) :
    Best d (accuracy d a) (optimum d a) (Cloning.success d a) :=
  ⟨⟨place d a,contract h,(success_pos h).trans_eq (placed_acceptance h).symm,
    (placed_local h).ge,placed_joint h,placed_acceptance h,constant_success h⟩,
    fun _ _ F => bound F h⟩

theorem at_most_one {F : J → Matrix3 d} (g : Contractive F) : acceptance F ≤ 1 := by
  rw [acceptance_eq,Ensemble.probability,div_le_iff₀ (Ensemble.dp d),one_mul,mass_total,sum_comm]
  have u := sum_le_sum (s:=univ) fun i _ => columns F g i
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] using u

theorem endpoint (d : ℕ) [NeZero d] : Best d 1 (1/d) 1 := by
  refine ⟨⟨append d,append_contract d,by rw [append_acceptance];norm_num,
    (append_match d).ge,append_both d,append_acceptance d,append_constant d⟩,?_⟩
  intro J inst F g m s
  rw [local_eq] at s
  exact ⟨by rw [joint_eq]; exact Ensemble.identity_bound _ (pos F m) s,
    fun _ => at_most_one g⟩

end Operational

end ClockNetwork.Cloning
