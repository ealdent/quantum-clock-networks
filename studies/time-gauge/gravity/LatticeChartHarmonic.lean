import LatticeChartBase
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Smooth realization of weighted spacetime Fourier records -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Term
variable (a : (Term E))
abbrev Joint (E : Type) := E × Point

def wavevector : (Joint E) →L[ℝ] ℝ :=
  {
    toFun := fun y => LocalHessian.phase a.p y.2 + a.n y.1
    map_add' := fun x y => by
      simp only [LocalHessian.phase,Prod.snd_add,Prod.fst_add,Pi.add_apply,mul_add,map_add,
        Finset.sum_add_distrib]
      ring
    map_smul' := fun r y => by
      simp only [Prod.smul_snd,Prod.smul_fst,phase_smul,map_smul,RingHom.id_apply,smul_eq_mul]
      ring
    cont := by unfold LocalHessian.phase; fun_prop }

def κ := ‖a.n‖ + a.size

theorem κ_nonneg : 0 ≤ a.κ := add_nonneg (norm_nonneg _) a.size_nonneg

theorem wavevector_bound : ‖a.wavevector‖ ≤ a.κ := by
  apply ContinuousLinearMap.opNorm_le_bound _ a.κ_nonneg
  intro y
  have h : |LocalHessian.phase a.p y.2| ≤ a.size * ‖y‖ := by
    rw [LocalHessian.phase,size,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm y.2 j).trans (norm_snd_le y)) (abs_nonneg _)
  change |LocalHessian.phase a.p y.2 + a.n y.1| ≤ _
  rw [κ,add_mul,add_comm (‖_‖ * ‖y‖)]
  exact (abs_add_le _ _).trans (add_le_add h (by
    rw [← Real.norm_eq_abs]
    exact (a.n.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) (norm_nonneg _))))

def profile (t : ℝ) := a.c * Real.sin (t + a.r)
def sample (y : (Joint E)) := eval y.2 (a.value y.1)

theorem sample_eq : a.sample = a.profile ∘ a.wavevector := by
  funext y
  change eval y.2 (a.c • sine a.p (a.n y.1+a.r)) =
    a.c * Real.sin (LocalHessian.phase a.p y.2 + a.n y.1+a.r)
  rw [map_smul,smul_eq_mul,sine_eval,add_assoc]

theorem profile_smooth : ContDiff ℝ ∞ a.profile :=
  contDiff_const.mul (contDiff_id.add contDiff_const).sin

theorem sample_smooth : ContDiff ℝ ∞ a.sample := by
  rw [sample_eq]
  exact a.profile_smooth.comp a.wavevector.contDiff

#print axioms wavevector_bound
#print axioms sample_smooth
end Term

end ADM.Quantum.LatticeChart
