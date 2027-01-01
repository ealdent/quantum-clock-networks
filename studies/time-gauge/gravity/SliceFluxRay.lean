import SliceFluxRapid
import LatticeExactProfile

/-! # Uniform bounds for the spacetime wave covectors -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
abbrev Joint := ℝ × Point

def ray (i : Index) : Joint →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => ν i * y.1 - LocalHessian.phase i.1.val.1 y.2
    map_add' := fun x y => by
      simp only [LocalHessian.phase,Prod.snd_add,Prod.fst_add,Pi.add_apply,mul_add,
        Finset.sum_add_distrib]
      ring
    map_smul' := fun r y => by
      simp only [Prod.smul_snd,Prod.smul_fst,LocalHessian.phase_smul,RingHom.id_apply,smul_eq_mul]
      ring }

theorem ray_bound (i : Index) : ‖ray i‖ ≤ 4 * ν i := by
  have hp := ν_pos i
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have h : |LocalHessian.phase i.1.val.1 y.2| ≤ ∑ _j : I, ν i * ‖y‖ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul (coord _ _) ((norm_le_pi_norm y.2 j).trans (norm_snd_le y))
      (abs_nonneg _) hp.le
  change |ν i * y.1 - LocalHessian.phase i.1.val.1 y.2| ≤ _
  have ht : |ν i * y.1| ≤ ν i * ‖y‖ := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (norm_fst_le y) hp.le
  refine (abs_sub _ _).trans ((add_le_add ht h).trans_eq ?_)
  rw [Fin.sum_univ_three]
  ring

#print axioms ray_bound

end ADM.Slice.GraphFlux
