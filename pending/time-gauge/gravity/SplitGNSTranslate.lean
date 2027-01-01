import SplitGNSSeed

/-! # Unitary translations of the completed history space -/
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

private def move (h : R) : Family →ₗ[ℂ] K :=
  Finsupp.lsum ℂ (fun f : R => (η (h+f)).toLinearMap)

private theorem move_inner (h : R) (u v : Family) :
    ⟪move h u,move h v⟫_ℂ = form u v := by
  simp only [move,Finsupp.lsum_apply,Finsupp.sum,form,LinearIsometry.coe_toLinearMap]
  rw [sum_inner]
  refine sum_congr rfl fun f _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [inner_η,add_sub_add_left_eq_sub]

private def raw (h : R) : Carrier →ₗᵢ[ℂ] K where
  toLinearMap := move h
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖move h u‖ ^ 2 = ‖u‖ ^ 2
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),move_inner]
    rfl

private def extend (h : R) : K →L[ℂ] K :=
  (raw h).toContinuousLinearMap.extend into.toContinuousLinearMap into_dense
    into.isometry.isUniformInducing

private theorem extend_into (h : R) (u : Carrier) : extend h (into u) = raw h u :=
  ContinuousLinearMap.extend_eq _ into.toContinuousLinearMap into_dense
    into.isometry.isUniformInducing u

private def shift (h : R) : K →ₗᵢ[ℂ] K where
  toLinearMap := (extend h).toLinearMap
  norm_map' z := by
    change ‖extend h z‖ = ‖z‖
    refine into_dense.induction_on z
      (isClosed_eq (extend h).continuous.norm continuous_norm) fun u => ?_
    rw [extend_into,LinearIsometry.norm_map,LinearIsometry.norm_map]

private theorem shift_η (h f : R) (x : Space) :
    shift h (η f x) = η (h+f) x := by
  change extend h (into (Finsupp.single f x)) = _
  rw [extend_into]
  change move h (Finsupp.single f x) = _
  rw [move,Finsupp.lsum_single]
  rfl

private theorem shift_zero (z : K) : shift 0 z = z := by
  refine induction_on (P:=fun y => shift 0 y = y) z
    (isClosed_eq (shift 0).continuous continuous_id) ?_ ?_
  · intro f x
    rw [shift_η,zero_add]
  intro a b ha hb
  rw [map_add,ha,hb]

private theorem shift_add (h g : R) (z : K) : shift (h+g) z = shift h (shift g z) := by
  refine induction_on (P:=fun y => shift (h+g) y = shift h (shift g y)) z
    (isClosed_eq (shift (h+g)).continuous ((shift h).continuous.comp (shift g).continuous)) ?_ ?_
  · intro f x
    rw [shift_η,shift_η,shift_η,add_assoc]
  intro a b ha hb
  rw [map_add,map_add,map_add,ha,hb]

private theorem shift_inverse {h g : R} (he : h+g = 0) :
    (shift h).toLinearMap.comp (shift g).toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro z
  change shift h (shift g z) = z
  rw [←shift_add,he,shift_zero]

/-- The unitary translation by h. Its inverse translates by −h. -/
def T (h : R) : K ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofLinearIsometry (shift h) (shift (-h)).toLinearMap
    (shift_inverse (add_neg_cancel h)) (shift_inverse (neg_add_cancel h))

theorem T_η (h f : R) (x : Space) : T h (η f x) = η (h+f) x := shift_η h f x

theorem T_zero (z : K) : T 0 z = z := shift_zero z

theorem T_add (h g : R) (z : K) : T (h+g) z = T h (T g z) := shift_add h g z

theorem T_symm (h : R) : (T h).symm = T (-h) := by
  ext
  rfl

#print axioms T
#print axioms T_η
#print axioms T_zero
#print axioms T_add
#print axioms T_symm
end ADM.Split.Finite.GNS
