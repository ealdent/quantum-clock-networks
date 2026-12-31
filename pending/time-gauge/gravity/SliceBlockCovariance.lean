import SliceBlockOperator

/-! # Exact spatial covariance and parameter continuity -/
noncomputable section
namespace ADM.Slice.Block
open Pair ContinuousLinearMap
open Reduction (Fixed Moves)
open scoped InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {U : X → F →ₗᵢ[ℂ] F}

variable [CompleteSpace E] [CompleteSpace F]

/-- The full intertwining only uses preservation of inner products.
The group laws are unnecessary for this identity. -/
theorem covariant (G : Op E) {B : X → E →L[ℂ] F}
    (hb : ∀ d x v, U d (B x v) = B (d+x) v) (d x : X) (v : Full E F) :
    T E U d (A G (B x) v) = A G (B (d+x)) (T E U d v) := by
  have h : ((B x)†) v.ofLp.2 = ((B (d+x))†) (U d v.ofLp.2) := by
    apply ext_inner_left ℂ
    intro w
    rw [adjoint_inner_right,adjoint_inner_right,← hb,LinearIsometry.inner_map_map]
  change join (G v.ofLp.1 + ((B x)†) v.ofLp.2) (U d (B x v.ofLp.1)) =
    join (G v.ofLp.1 + ((B (d+x))†) (U d v.ofLp.2)) (B (d+x) v.ofLp.1)
  rw [h,hb]

theorem moves (G : Op E) {B : X → E →L[ℂ] F}
    (hb : ∀ d x v, U d (B x v) = B (d+x) v) :
    Moves (J E F) (T E U) (fun x => A G (B x)) := by
  intro d x v
  rw [A_J,A_J]
  change join _ (U d (B x v)) = _
  rw [hb]
  rfl

theorem sub_eq (G H : Op E) (B C : E →L[ℂ] F) :
    A G B - A H C = A (G-H) (B-C) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sub_apply,A_apply,A_apply,A_apply,map_sub,sub_apply,sub_apply,sub_apply,
    sub_add_sub_comm]
  rfl

theorem difference (G H : Op E) (B C : E →L[ℂ] F) :
    ‖A G B - A H C‖ ≤ ‖G-H‖ + ‖B-C‖ := by
  rw [sub_eq]
  exact bound_sharp _ _

theorem A_continuous {P : Type*} [TopologicalSpace P] {G : P → Op E} {B : P → E →L[ℂ] F}
    (hg : Continuous G) (hb : Continuous B) : Continuous (fun p => A (G p) (B p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => difference (G q) (G p) (B q) (B p)) ?_
  simpa only [sub_self,norm_zero,add_zero] using
    (((hg.tendsto p).sub_const (G p)).norm.add ((hb.tendsto p).sub_const (B p)).norm)

theorem A_strong {P : Type*} [TopologicalSpace P] {G : P → Op E} {B : P → E →L[ℂ] F}
    (hg : Continuous G) (hb : Continuous B) (v : Full E F) :
    Continuous (fun p => A (G p) (B p) v) :=
  (A_continuous hg hb).clm_apply continuous_const

#print axioms covariant
#print axioms moves
#print axioms difference
#print axioms A_strong
end ADM.Slice.Block
