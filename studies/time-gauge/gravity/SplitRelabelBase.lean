import SplitGNS

/-! # Variance-preserving additive relabelings of the Gaussian completion -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


theorem relabel_inverse_variance (A : R ≃+ R) (hA : ∀ f, variance (A f) = variance f) :
    ∀ f, variance (A.symm f) = variance f := by
  intro f
  rw [←hA (A.symm f),A.apply_symm_apply]

theorem relabel_trans_variance (A B : R ≃+ R)
    (hA : ∀ f, variance (A f) = variance f) (hB : ∀ f, variance (B f) = variance f) :
    ∀ f, variance ((A.trans B) f) = variance f := by
  intro f
  rw [AddEquiv.trans_apply,hB,hA]

/-- It suffices to check a unitary equality on the copies indexed by lapses. -/
theorem unitary_ext {U V : K ≃ₗᵢ[ℂ] K} (h : ∀ f x, U (η f x) = V (η f x)) : U = V := by
  apply LinearIsometryEquiv.ext
  intro z
  refine induction_on (P:=fun w => U w = V w) z
    (isClosed_eq U.continuous V.continuous) h ?_
  intro a b ha hb
  rw [map_add,map_add,ha,hb]

namespace Relabeling

private def move (A : R ≃+ R) : Family →ₗ[ℂ] K :=
  Finsupp.lsum ℂ fun f : R => (η (A f)).toLinearMap

variable (A : R ≃+ R) (hA : ∀ f, variance (A f) = variance f)

private theorem move_inner (hA : ∀ f, variance (A f) = variance f) (u v : Family) :
    ⟪move A u,move A v⟫_ℂ = form u v := by
  simp only [move,Finsupp.lsum_apply,Finsupp.sum,form,LinearIsometry.coe_toLinearMap]
  rw [sum_inner]
  refine sum_congr rfl fun f _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [inner_η,←map_sub,hA]

private def raw (hA : ∀ f, variance (A f) = variance f) : Carrier →ₗᵢ[ℂ] K where
  toLinearMap := move A
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖move A u‖ ^ 2 = ‖u‖ ^ 2
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),move_inner A hA]
    rfl

private def extension (hA : ∀ f, variance (A f) = variance f) : K →L[ℂ] K :=
  (raw A hA).toContinuousLinearMap.extend into.toContinuousLinearMap into_dense
    into.isometry.isUniformInducing

private theorem extension_into (u : Carrier) : extension A hA (into u) = raw A hA u :=
  ContinuousLinearMap.extend_eq _ into.toContinuousLinearMap into_dense
    into.isometry.isUniformInducing u

private def action (hA : ∀ f, variance (A f) = variance f) : K →ₗᵢ[ℂ] K where
  toLinearMap := (extension A hA).toLinearMap
  norm_map' z := by
    change ‖extension A hA z‖ = ‖z‖
    refine into_dense.induction_on z
      (isClosed_eq (extension A hA).continuous.norm continuous_norm) fun u => ?_
    rw [extension_into,LinearIsometry.norm_map,LinearIsometry.norm_map]

private theorem action_η (f : R) (x : Space) :
    action A hA (η f x) = η (A f) x := by
  change extension A hA (into (Finsupp.single f x)) = _
  rw [extension_into]
  change move A (Finsupp.single f x) = _
  rw [move,Finsupp.lsum_single]
  rfl

private theorem action_inverse (B : R ≃+ R) (hB : ∀ f, variance (B f) = variance f)
    (h : ∀ f, A (B f) = f) :
    (action A hA).toLinearMap.comp (action B hB).toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro z
  change action A hA (action B hB z) = z
  refine induction_on (P:=fun w => action A hA (action B hB w) = w) z
    (isClosed_eq ((action A hA).continuous.comp (action B hB).continuous) continuous_id) ?_ ?_
  · intro f x
    rw [action_η,action_η,h]
  intro a b ha hb
  rw [map_add,map_add,ha,hb]

end Relabeling

open Relabeling

/-- The canonical lift of a variance-preserving additive lapse bijection. -/
def relabel (A : R ≃+ R) (hA : ∀ f, variance (A f) = variance f) : K ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofLinearIsometry (action A hA)
    (action A.symm (relabel_inverse_variance A hA)).toLinearMap
    (action_inverse A hA A.symm (relabel_inverse_variance A hA) A.apply_symm_apply)
    (action_inverse A.symm (relabel_inverse_variance A hA) A hA A.symm_apply_apply)

theorem relabel_η (A : R ≃+ R) (hA : ∀ f, variance (A f) = variance f)
    (f : R) (x : Space) : relabel A hA (η f x) = η (A f) x :=
  action_η A hA f x

#print axioms relabel_inverse_variance
#print axioms relabel_trans_variance
#print axioms unitary_ext
#print axioms relabel
#print axioms relabel_η
end ADM.Split.Finite.GNS
