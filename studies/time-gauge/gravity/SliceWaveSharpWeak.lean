import SliceWaveSharpLift

/-! # Exact spacetime covariance and exact weak locality for the bounded lift -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

open LocalAction.Torus (chord)
variable {δ r t : ℝ} {x y : X}

theorem time_lift (r t δ : ℝ) (x : X) (v : H) :
    time (-r) (lift t δ x v) = lift (r+t) δ x (time (-r) v) := by
  have h (w : H) : time (-r) (off t δ x w) = off (r+t) δ x (time (-r) w) := by
    rw [off_apply,off_apply,tail_time,time_project,time_defect]
  rw [lift,lift,add_apply,add_apply,add_apply,add_apply,map_add,map_add,
    adj_cov _ _ (time_onto (-r)) _ _ h,h,
    diagonal_apply,diagonal_apply,time_project,time_reduced,time_meter]

theorem space_onto (d : X) : Function.Surjective (space d) := by
  intro v
  refine ⟨space (-d) v,?_⟩
  rw [← Particles.space_add,add_neg_cancel]
  apply lp.ext
  funext μ
  rw [Particles.space_entry,show angle μ.sum 0 = 0 by simp [angle],Particles.phase_zero,one_mul]

theorem space_project (d : X) (v : H) : project (space d v) = project v :=
  fixed.adjoint_shift d v

theorem space_lift (t δ : ℝ) (d x : X) (v : H) :
    space d (lift t δ x v) = lift t δ (d+x) (space d v) := by
  have h (w : H) : space d (off t δ x w) = off t δ (d+x) (space d w) := by
    rw [off_apply,off_apply,tail_space,space_project]
  rw [lift,lift,add_apply,add_apply,add_apply,add_apply,map_add,map_add,
    adj_cov _ _ (space_onto d) _ _ h,h,diagonal_apply,diagonal_apply,
    space_project,fixed.stable]

theorem action_move (t δ : ℝ) (v : E) (d x : X) :
    space d (action t δ x v) = action t δ (d+x) v := by
  rw [action,space_lift,fixed.stable]; rfl

theorem orth_tail (t δ : ℝ) (x : X) (v w : E) : ⟪inc v,tail t δ x w⟫_ℂ = 0 := by
  change ⟪inc.toContinuousLinearMap v,_⟫_ℂ = 0
  rw [← adjoint_inner_right]
  change ⟪v,project (tail t δ x w)⟫_ℂ = 0
  rw [tail_project,inner_zero_right]

theorem action_inner (r t δ : ℝ) (x y : X) (v w : E) :
    ⟪action r δ x v,action t δ y w⟫_ℂ = ⟪meter r v,meter t w⟫_ℂ +
      ⟪tail r δ x (defect v),tail t δ y (defect w)⟫_ℂ := by
  rw [action_eq,action_eq,inner_add_left,inner_add_right,inner_add_right,orth_tail,
    ← inner_conj_symm (tail _ _ _ _) (inc _),orth_tail,map_zero,add_zero,zero_add,inc.inner_map_map]

theorem action_form (hd : 0 < δ) (hu : δ ≤ 1)
    (h : δ + |t-r|/2 < chord x y) (v w : E) :
    ⟪action r δ x v,action t δ y w⟫_ℂ = ⟪action t δ y v,action r δ x w⟫_ℂ := by
  rw [action_inner,action_inner,← sub_eq_zero,add_sub_add_comm,meter_form,tail_pair hd hu h,
    neg_mul,add_neg_cancel]

/-- The full commutator vanishes between arbitrary translation-fixed vectors. -/
theorem compress_local (hd : 0 < δ) (hu : δ ≤ 1) (h : δ + |t-r|/2 < chord x y) :
    compress inc (lift r δ x * lift t δ y - lift t δ y * lift r δ x) = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  have hr : (lift r δ x)† = lift r δ x := lift_self _ _ _
  have ht : (lift t δ y)† = lift t δ y := lift_self _ _ _
  rw [compress_apply,zero_apply,inner_zero_right,adjoint_inner_right,sub_apply,
    inner_sub_right,mul_apply,mul_apply,← adjoint_inner_left,← adjoint_inner_left (lift t δ y) _ (inc.toContinuousLinearMap v),
    hr,ht,sub_eq_zero]
  exact action_form hd hu h v w

#print axioms time_lift
#print axioms space_lift
#print axioms action_form
#print axioms compress_local
end Bounded
end ADM.Slice.WaveSharp
