import LapseBudgetSingular
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! # Absolute real series of position insertions -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Mode → E} {C : ℝ}

abbrev Coeff := lp (fun _ : Mode => ℝ) 1

theorem coeff_sum (a : Coeff) : Summable fun k => ‖a k‖ := by
  simpa using (lp.memℓp a).summable (by simp)

theorem coeff_norm (a : Coeff) : (∑' k, ‖a k‖) = ‖a‖ := by
  simpa using (lp.norm_rpow_eq_tsum (by simp) a).symm

omit [CompleteSpace E] in
theorem synth_sum (hu : ∀ k, ‖U k‖ ≤ C) (a : Coeff) :
    Summable fun k => ‖a k • U k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)) ((coeff_sum a).mul_right C)

def synthLin (hu : ∀ k, ‖U k‖ ≤ C) : Coeff →ₗ[ℝ] E where
  toFun a := ∑' k, a k • U k
  map_add' a b := by
    simp only [lp.coeFn_add,Pi.add_apply,add_smul]
    exact (synth_sum hu a).of_norm.tsum_add (synth_sum hu b).of_norm
  map_smul' r a := by
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
    exact (synth_sum hu a).of_norm.tsum_const_smul r

def synth (hu : ∀ k, ‖U k‖ ≤ C) : Coeff →L[ℝ] E :=
  (synthLin hu).mkContinuous C fun a => by
    refine (norm_tsum_le_tsum_norm (synth_sum hu a)).trans ?_
    refine ((synth_sum hu a).tsum_le_tsum (fun k => ?_)
      ((coeff_sum a).mul_right C)).trans_eq ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)
    rw [tsum_mul_right,coeff_norm,mul_comm]

def pin (k : Mode) : Coeff := lp.single 1 k 1

theorem pin_norm (k : Mode) : ‖pin k‖ = 1 := by
  rw [pin,lp.norm_single (by norm_num),norm_one]

theorem synth_pin (hu : ∀ k, ‖U k‖ ≤ C) (k : Mode) : synth hu (pin k) = U k := by
  change (∑' j, pin k j • U j) = _
  rw [tsum_eq_single k]
  · simp [pin]
  intro j hj
  simp [pin,hj]
#print axioms coeff_sum
#print axioms coeff_norm
#print axioms synth_sum
#print axioms pin_norm
#print axioms synth_pin

end ADM.LapseShell.Budget
