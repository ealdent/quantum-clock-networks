import TorusExact

/-! # Algebraic coinvariants of partial differentiation

A finite elimination of the three coordinate derivatives suffices.
No continuity of the linear map out of smooth functions is used.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 700000

private def eliminate (i : Fin 3) (f : R) : R :=
  f - chart.d i ((2*Real.pi)⁻¹ • firstMoment i f)

private theorem eliminated (i : Fin 3) (f : R) : chart.d i (eliminate i f) = 0 := by
  rw [eliminate,map_sub,Derivation.map_smul,Derivation.map_smul,d_firstMoment,d_firstMoment,
    firstMoment_second,inv_smul_smul₀ Real.two_pi_pos.ne',sub_self]

private theorem still_zero (i k : Fin 3) {f : R} (h : chart.d k f = 0) :
    chart.d k (eliminate i f) = 0 := by
  have z : (2*Real.pi)⁻¹ • (0:R) = 0 := by
    apply eval_ext
    intro x
    rw [map_smul,map_zero,smul_zero]
  rw [eliminate,map_sub,chart.commute k i,Derivation.map_smul,d_firstMoment,h,map_zero,z,
    map_zero,sub_zero]

private def reduce (f : R) := eliminate 2 (eliminate 1 (eliminate 0 f))

private theorem reduced (f : R) : reduce f = avg f • (1 : R) := by
  have hd (i : Fin 3) : chart.d i (reduce f) = 0 := by
    unfold reduce
    fin_cases i
    · exact still_zero _ _ (still_zero _ _ (eliminated _ _))
    · exact still_zero _ _ (eliminated _ _)
    · exact eliminated _ _
  rw [scalar_of_d_zero _ hd,Algebra.algebraMap_eq_smul_one]
  simp only [reduce,eliminate,map_sub,stokes,sub_zero]

theorem average_unique {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : R →ₗ[ℝ] E) (h : ∀ i f, F (chart.d i f) = 0) (f : R) :
    F f = avg f • F 1 := by
  have u (i : Fin 3) (a : R) : F (eliminate i a) = F a := by rw [eliminate,map_sub,h,sub_zero]
  have e := congrArg F (reduced f)
  simpa only [reduce,u,map_smul] using e

#print axioms average_unique
end ADM.Quantum.DensityCov
