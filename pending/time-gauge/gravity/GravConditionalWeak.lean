import GravConditionalEscape
import Mathlib.Topology.Algebra.Module.WeakDual

/-! # Escape even for varying energies and varying symmetric fibre terms -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

variable (u : Interaction) (r : Stationary.Critical u)
variable {ι : Type} {l : Filter ι} {v d : ι → Space} {c : ι → ℝ}
    (h : ∀ i, (v i,d i) ∈ closure (sums u r)) (hv : ∀ i, ‖v i‖ = 1)
    (he : Tendsto (fun i => d i - (c i:ℂ) • v i) l (𝓝 0))
include h hv he

theorem interval_escape {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => ‖interval a b (v i)‖) l (𝓝 0) := by
  have hb := (tendsto_zero_iff_norm_tendsto_zero.mp he).mul_const ((b-a)/(3/2))
  rw [zero_mul] at hb
  have ht : Tendsto (fun i => ‖interval a b (v i)‖^2) l (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) _ hb
    intro i
    simpa only [hv,one_mul] using interval_bound u r (h i) hab (c i)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

theorem weak_inner (x : Space) : Tendsto (fun i => ⟪x,v i⟫_ℂ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨t,ht,hs⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((interval_exhaust x).eventually (gt_mem_nhds (half_pos hε)))).exists
  have hx := (interval_escape u r h hv he (neg_le_self ht)).const_mul ‖x‖
  rw [mul_zero] at hx
  filter_upwards [hx.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [dist_zero_right]
  have hn : ⟪interval (-t) t x,v i⟫_ℂ = ⟪x,interval (-t) t (v i)⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (Rate.logEvent_selfAdjoint (measurableSet_Ioc (a:= -t) (b:=t)))) x (v i)
  have e : ⟪x,v i⟫_ℂ = ⟪x - interval (-t) t x,v i⟫_ℂ + ⟪x,interval (-t) t (v i)⟫_ℂ := by
    rw [inner_sub_left,hn,sub_add_cancel]
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans_lt ?_
  rw [hv,mul_one]
  exact (add_lt_add hs hi).trans_eq (add_halves ε)

theorem weak_zero : Tendsto (fun i => toWeakSpace ℂ Space (v i)) l (𝓝 0) := by
  let B := (topDualPairing ℂ Space).flip
  have hb : Function.Injective B := by
    intro x y hxy
    refine ext_inner_left ℂ fun z => ?_
    exact DFunLike.congr_fun hxy (InnerProductSpace.toDual ℂ Space z)
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto B hb).mpr fun L => ?_
  change Tendsto (fun i => L (v i)) l (𝓝 (L 0))
  rw [map_zero]
  let y := (InnerProductSpace.toDual ℂ Space).symm L
  apply (weak_inner u r h hv he y).congr'
  exact Eventually.of_forall fun i =>
    InnerProductSpace.toDual_symm_apply (x:=v i) (y:=L)

#print axioms interval_escape
#print axioms weak_inner
#print axioms weak_zero
end ADM.Quantum.GravJoint.Conditional
