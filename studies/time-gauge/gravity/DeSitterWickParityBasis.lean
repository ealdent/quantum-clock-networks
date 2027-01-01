import DeSitterWickParitySign

/-! # A unitary involution on the prepared translation-fixed Hilbert space -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


variable (e : Catalog) (c t : ℝ)

def graded (w : Balanced e) := paritySign w.val • prepared e c t w

theorem graded_orthonormal : Orthonormal ℂ (graded e c t) := by
  classical
  rw [orthonormal_iff_ite]
  intro w z
  rw [graded,graded,inner_smul_left,inner_smul_right,sign_real,
    orthonormal_iff_ite.mp (prepared_orthonormal e c t)]
  by_cases h : w = z
  · simp [h,sign_sq]
  · simp [h]

theorem graded_total : (Submodule.span ℂ (Set.range (graded e c t)))ᗮ = ⊥ := by
  have he : core e c t ≤ Submodule.span ℂ (Set.range (graded e c t)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have h : graded e c t w ∈ Submodule.span ℂ (Set.range (graded e c t)) :=
      Submodule.subset_span ⟨w,rfl⟩
    have hs := Submodule.smul_mem _ (paritySign w.val) h
    rwa [graded,smul_smul,sign_sq,one_smul] at hs
  exact eq_bot_iff.mpr ((Submodule.orthogonal_le he).trans_eq (prepared_total _ _ _))

def gradedBasis : HilbertBasis (Balanced e) ℂ (↥(fixed e)) :=
  HilbertBasis.mkOfOrthogonalEqBot (graded_orthonormal e c t) (graded_total e c t)

def parity : ↥(fixed e) ≃ₗᵢ[ℂ] ↥(fixed e) :=
  (occupation e c t).repr.trans (gradedBasis e c t).repr.symm

theorem parity_prepared (w : Balanced e) :
    parity e c t (prepared e c t w) = paritySign w.val • prepared e c t w := by
  classical
  rw [parity,LinearIsometryEquiv.trans_apply,← occupation_apply e c t w,
    HilbertBasis.repr_self,HilbertBasis.repr_symm_single,occupation_apply]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (graded_orthonormal e c t)
    (graded_total e c t)) w

theorem invol (x : fixed e) : parity e c t (parity e c t x) = x := by
  have h := expansion e c t x
  have hm := (h.mapL (parity e c t).toContinuousLinearEquiv.toContinuousLinearMap).mapL
    (parity e c t).toContinuousLinearEquiv.toContinuousLinearMap
  change HasSum (fun w => parity e c t (parity e c t (coord e c t x w • prepared e c t w))) _ at hm
  simp only [map_smul,parity_prepared] at hm
  simp only [smul_smul,sign_sq,one_smul] at hm
  exact hm.unique h

theorem parity_state : parity e c t (state e c t) = state e c t := by
  rw [← vacuum_val e c t]
  change parity e c t (prepared e c t (vacant e)) = _
  rw [parity_prepared]
  simp [paritySign,particles,vacuum,test,vacant]

#print axioms parity_prepared
#print axioms invol
#print axioms parity_state
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
