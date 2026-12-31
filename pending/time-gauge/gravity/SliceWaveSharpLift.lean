import SliceWaveSharpEvolution

/-! # Bounded self-adjoint lifts on the same positive-energy Hilbert space -/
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

def diagonal (t : ℝ) : Pair.Op H :=
  inc.toContinuousLinearMap ∘L (meter t ∘L project)
def off (t δ : ℝ) (x : X) : Pair.Op H := tail t δ x ∘L (defect ∘L project)
def lift (t δ : ℝ) (x : X) : Pair.Op H := diagonal t + off t δ x + (off t δ x)†

theorem diagonal_apply (t : ℝ) (v : H) : diagonal t v = inc (meter t (project v)) := rfl

theorem off_apply (t δ : ℝ) (x : X) (v : H) :
    off t δ x v = tail t δ x (defect (project v)) := rfl

theorem diagonal_self (t : ℝ) : (diagonal t)† = diagonal t := by
  have h : (meter t)† = meter t := meter_self _
  rw [diagonal,adjoint_comp,adjoint_comp,h,project,adjoint_adjoint]
  rfl

theorem lift_self (t δ : ℝ) (x : X) : IsSelfAdjoint (lift t δ x) := by
  change (lift t δ x)† = lift t δ x
  rw [lift,map_add,map_add,adjoint_adjoint,diagonal_self,add_right_comm]

theorem diagonal_bound (t : ℝ) : ‖diagonal t‖ ≤ 2 := by
  apply opNorm_le_bound _ (by norm_num)
  intro v
  have hp : ‖project‖ ≤ 1 := by
    rw [project,adjoint.norm_map]
    exact inc.norm_toContinuousLinearMap_le
  rw [diagonal_apply,LinearIsometry.norm_map]
  exact ((meter t).le_of_opNorm_le (meter_norm _) _).trans
    (mul_le_mul_of_nonneg_left ((project.le_of_opNorm_le hp v).trans_eq (one_mul _)) (by norm_num))

theorem off_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    ‖off t δ x‖ ≤ bound / δ := by
  have hp : ‖project‖ ≤ 1 := by
    rw [project,adjoint.norm_map]
    exact inc.norm_toContinuousLinearMap_le
  refine (opNorm_comp_le _ _).trans ?_
  have ha : ‖defect ∘L project‖ ≤ 1 := (opNorm_comp_le _ _).trans
    ((mul_le_mul defect_bound hp (norm_nonneg project) zero_le_one).trans_eq (one_mul _))
  exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans (tail_norm hd hu t x)

def ceiling := 2 + 2 * bound

theorem lift_bound {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    ‖lift t δ x‖ ≤ ceiling / δ := by
  rw [lift]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [adjoint.norm_map,ceiling,le_div_iff₀ hd]
  have ht := (le_div_iff₀ hd).mp (off_bound hd hu t x)
  nlinarith only [ht,mul_le_mul_of_nonneg_right (diagonal_bound t) hd.le,hu]

theorem off_void (t δ : ℝ) (x : X) (v : E) : ((off t δ x)†) (inc v) = 0 := by
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right,inner_zero_right,off_apply]
  change ⟪_,inc.toContinuousLinearMap v⟫_ℂ = 0
  rw [← adjoint_inner_left]
  exact (congrArg (fun w => ⟪w,v⟫_ℂ) (tail_project _ _ _ _)).trans (inner_zero_left _)

def action (t δ : ℝ) (x : X) (v : E) : H := lift t δ x (inc v)

theorem action_eq (t δ : ℝ) (x : X) (v : E) :
    action t δ x v = inc (meter t v) + tail t δ x (defect v) := by
  rw [action,lift,add_apply,add_apply,diagonal_apply,off_apply,off_void,
    Particles.project_id,add_zero]

theorem action_project (t δ : ℝ) (x : X) (v : E) :
    project (action t δ x v) = meter t v := by
  rw [action_eq,map_add,Particles.project_id,tail_project,add_zero]

theorem exact_reading (t δ : ℝ) (x : X) : compress inc (lift t δ x) = meter t :=
  ContinuousLinearMap.ext (action_project t δ x)

#print axioms lift_self
#print axioms lift_bound
#print axioms exact_reading
end Bounded
end ADM.Slice.WaveSharp
