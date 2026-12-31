import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import SignalInfo.Extension.Deficiency

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Extend a Hilbert space contraction by continuity and zero on the orthogonal complement. -/
theorem extendSmall (S : Submodule ℂ H) (f : S →L[ℂ] H) (h : ‖f‖ ≤ 1) :
    ∃ U : H →L[ℂ] H, ‖U‖ ≤ 1 ∧ ∀ x : S, U x = f x := by
  let J : S →ₗᵢ[ℂ] S.topologicalClosure :=
    ⟨Submodule.inclusion S.le_topologicalClosure,fun _ => rfl⟩
  let e := J.toContinuousLinearMap
  have d : DenseRange e :=
    (denseRange_inclusion_iff (show (S : Set H) ⊆ closure (S : Set H) from subset_closure)).mpr
      (Set.Subset.refl _)
  have i := J.isometry.isUniformInducing
  let g := f.extend e d i
  have b : ‖g‖ ≤ 1 := by
    have a := f.opNorm_extend_le e d (N := 1) (fun x => by simp [e])
    exact le_trans a (by simpa)
  let P := S.topologicalClosure.orthogonalProjection
  refine ⟨g.comp P,(g.opNorm_comp_le P).trans (mul_le_one₀ b (norm_nonneg _)
    S.topologicalClosure.orthogonalProjection_norm_le),?_⟩
  intro x
  have l : P x = e x := S.topologicalClosure.orthogonalProjection_mem_subspace_eq_self (e x)
  rw [ContinuousLinearMap.comp_apply,l]
  exact f.extend_eq e d i x

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem factorSmall (A B : V →ₗ[ℂ] H) (le : ∀ v, ‖B v‖ ≤ ‖A v‖) :
    ∃ C : H →L[ℂ] H, ‖C‖ ≤ 1 ∧ ∀ v, C (A v) = B v := by
  obtain ⟨g,e⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have r (x : LinearMap.range A) : A (g x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun e x)
  let f := B.comp g
  have b (x : LinearMap.range A) : ‖f x‖ ≤ (1:ℝ)*‖x‖ := by
    rw [one_mul]
    exact (le (g x)).trans_eq (congrArg norm (r x))
  obtain ⟨C,c,t⟩ := extendSmall _ (f.mkContinuous 1 b) (f.mkContinuous_norm_le zero_le_one b)
  refine ⟨C,c,fun v => ?_⟩
  have s := t (A.rangeRestrict v)
  change C (A v) = B (g (A.rangeRestrict v)) at s
  rw [s,← sub_eq_zero,← map_sub]
  apply norm_le_zero_iff.mp
  refine (le _).trans ?_
  rw [map_sub,r]
  simp

def modulus (A : H →L[ℂ] H) := CFC.sqrt (star A * A)

theorem sqrtPair {A : H →L[ℂ] H} (a : 0 ≤ A) (x y : H) :
    ⟪CFC.sqrt A x, CFC.sqrt A y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  have h : adjoint (CFC.sqrt A) = CFC.sqrt A :=
    (nonneg_iff_isPositive _ |>.mp (CFC.sqrt_nonneg A)).isSelfAdjoint
  rw [← adjoint_inner_right,h,← ContinuousLinearMap.mul_apply,CFC.sqrt_mul_sqrt_self _ a]

theorem polarFactor (A : H →L[ℂ] H) :
    ∃ C : H →L[ℂ] H, ‖C‖ ≤ 1 ∧ ∀ x, C (A x) = modulus A x := by
  apply factorSmall A.toLinearMap (modulus A).toLinearMap
  intro x
  have h := sqrtPair (star_mul_self_nonneg A) x x
  rw [ContinuousLinearMap.mul_apply,star_eq_adjoint,adjoint_inner_right] at h
  have e := congrArg (RCLike.re (K := ℂ)) h
  simp only [inner_self_eq_norm_sq] at e
  change ‖CFC.sqrt (star A * A) x‖ ≤ ‖A x‖
  rw [star_eq_adjoint]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e.le

end SignalRead.Extension
