import SplitLimitGrid
import SplitLimitJets

/-! # One-sided differences and convergence of ordered spatial derivatives -/
noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace Contact
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 400000
set_option maxRecDepth 3200

/-- False takes the forward neighbor, true the backward neighbor. -/
def edgeVec (n : ℕ) (i : Axis) (b : Bool) : Point :=
  (if b then -mesh n else mesh n) • axis i

/-- The denominator stays positive for both directions. -/
def edgeDelta (n : ℕ) (i : Axis) (b : Bool) (f : R) : R :=
  (mesh n)⁻¹ • (translate (edgeVec n i b) f - f)

theorem edgeVec_zero (i : Axis) (b : Bool) :
    Tendsto (fun n => edgeVec n i b) atTop (𝓝 0) := by
  cases b
  · simpa [edgeVec] using mesh_zero.smul_const (axis i)
  simpa [edgeVec] using mesh_zero.neg.smul_const (axis i)

/-- The reversed edge is the negative forward difference at its other endpoint. -/
theorem edgeDelta_reverse (n : ℕ) (i : Axis) (f : R) :
    edgeDelta n i true f = -translate (edgeVec n i true) (edgeDelta n i false f) := by
  apply eval_ext
  intro x
  simp only [edgeDelta, edgeVec, Bool.false_eq_true, if_false, if_true, map_smul, map_sub,
    map_neg, eval_translate, smul_eq_mul, neg_smul, add_assoc, neg_add_cancel, add_zero]
  ring

private theorem edge_forward_value (n : ℕ) (i : Axis) (f : R) (x : Point) :
    ∃ t : ℝ, ‖t‖ ≤ mesh n ∧
      eval x (edgeDelta n i false f) = eval (x + t • axis i) (chart.d i f) := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun u => eval (x + u • axis i) f)
    (fun u => eval (x + u • axis i) (chart.d i f))
    (mesh_pos n)
    (fun u _ => (hasDerivAt_axis i f x u).continuousAt.continuousWithinAt)
    (fun u _ => hasDerivAt_axis i f x u)
  refine ⟨t, by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2.le, ?_⟩
  rw [he]
  simp only [edgeDelta, edgeVec, Bool.false_eq_true, if_false, map_smul, map_sub,
    eval_translate, smul_eq_mul, zero_smul, add_zero, sub_zero, div_eq_mul_inv]
  rw [mul_comm]

variable {F : ℕ → R} {f : R}

private theorem joint_forward (i : Axis)
    (hf : Joint (fun n => chart.d i (F n)) (chart.d i f)) :
    Joint (fun n => edgeDelta n i false (F n)) (chart.d i f) := by
  choose t ht he using fun (p : ℕ × Point) => edge_forward_value p.1 i (F p.1) p.2
  intro x
  have ht0 : Tendsto t (atTop ×ˢ 𝓝 x) (𝓝 0) :=
    squeeze_zero_norm ht (mesh_zero.comp tendsto_fst)
  have hv : Tendsto (fun p => t p • axis i) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [zero_smul] using ht0.smul_const (axis i)
  simp only [he]
  exact hf.move x _ hv

private theorem jets_forward (hf : Jets F f) (i : Axis) :
    Jets (fun n => edgeDelta n i false (F n)) (chart.d i f) := by
  intro is
  have hp (a : R) (n : ℕ) :
      partials is (edgeDelta n i false a) = edgeDelta n i false (partials is a) := by
    simp only [edgeDelta, map_smul, map_sub, partials_translate]
  have hd : partials is (chart.d i f) = chart.d i (partials is f) := by
    clear hp
    induction is with
    | nil => rfl
    | cons j js ih =>
      change chart.d j (partials js (chart.d i f)) = chart.d i (chart.d j (partials js f))
      rw [ih, chart.commute j i]
  simp only [hp, hd]
  exact joint_forward i (F := fun n => partials is (F n)) (f := partials is f) (hf (i :: is))

theorem Jets.edge (hf : Jets F f) (i : Axis) (b : Bool) :
    Jets (fun n => edgeDelta n i b (F n)) (if b then -(chart.d i f) else chart.d i f) := by
  cases b
  · exact jets_forward hf i
  simp only [edgeDelta_reverse, if_true]
  exact ((jets_forward hf i).translate (edgeVec_zero i true)).neg

#print axioms edgeVec
#print axioms edgeDelta
#print axioms edgeVec_zero
#print axioms edgeDelta_reverse
#print axioms Jets.edge

end ADM.SplitLimit
