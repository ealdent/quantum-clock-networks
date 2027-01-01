import TorusHelixScalar
import TorusAtlasUnique

/-! # A scalar IVT and uniqueness in the full atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

open LatticeChart (Complement Mcost cost_delta vectorEq scalarEq)
open LatticeLift (sym_scale pair_rate)

theorem trace_continuous (c : ℝ) (y : Params) : Continuous (traceEquation c y) := by
  unfold traceEquation equation kinetic traceTerm
  fun_prop

theorem near_continuous (s c r : ℝ) :
    ContinuousAt (fun y => traceEquation c y r) (origin s) := by
  unfold traceEquation equation kinetic traceTerm
  fun_prop (disch := simp [origin])

theorem small_root (u : Atlas s c) :
    ∀ᶠ y in 𝓝 (origin s), ∃ r, |r| ≤ 2*u.M ∧ traceEquation c y r = 0 := by
  let D := Real.exp (-s)/c
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 < t ∧ t < 2*u.M ∧ 0 < 1 + D*(-t) ∧ 0 < 1+D*t := by
    have hm : 0 < 2*u.M := mul_pos zero_lt_two u.bounds.rad.pos
    have h₁ : ContinuousAt (fun t => 1+D*(-t)) 0 := by fun_prop
    have h₂ : ContinuousAt (fun t => 1+D*t) 0 := by fun_prop
    have hlt : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hlt (gt_mem_nhds hm),
      hlt (h₁.eventually (lt_mem_nhds (show 0 < 1 + D*(-0) by simp))),
      hlt (h₂.eventually (lt_mem_nhds (show 0 < 1 + D*0 by simp)))] with t ht hu hv hw
    exact ⟨ht,hu,hv,hw⟩
  obtain ⟨t,ht,hm,h₁,h₂⟩ := e.exists
  have hn : traceEquation c (origin s) (-t) < 0 := by
    rw [traceEquation_origin]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (neg_lt_zero.mpr ht)) h₁
  have hp : 0 < traceEquation c (origin s) t := by
    rw [traceEquation_origin]
    exact mul_pos (mul_pos (by norm_num) ht) h₂
  filter_upwards [(near_continuous s c (-t)).eventually (gt_mem_nhds hn),
    (near_continuous s c t).eventually (lt_mem_nhds hp)] with y hy hy'
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show -t ≤ t by linarith)
    (trace_continuous c y).continuousOn (show (0:ℝ) ∈ _ from ⟨hy.le,hy'.le⟩)
  exact ⟨r,(abs_le.mpr hr).trans hm.le,he⟩

theorem complement_trace (r : ℝ) : Complement (r • (delta : Tensor R)) := by
  refine ⟨sym_scale delta_sym _,fun B _ ht _ => ?_⟩
  rw [pair_rate,pair_comm,ht,smul_zero,map_zero]

theorem cost_trace {r : ℝ} (hr : |r| ≤ 2*u.M) :
    Mcost (fun _ : ℝ => r • (delta : Tensor R)) (2*u.M) := by
  intro i j
  exact ((cost_delta (E := ℝ) i j).scale r).mono (by simpa only [mul_one] using hr)

variable {y : Params}

theorem solve_trace (hd : Ball s u.t (lift y)) {r : ℝ} (hr : |r| ≤ 2*u.M)
    (he : traceEquation c y r = 0) :
    u.Z (lift y) = r • (delta : Tensor R) := by
  symm
  apply u.unique_projected hd (complement_trace r) (cost_trace hr)
  · apply eval_ext; intro p
    exact (traceEquation_eval hd r p).trans (he.trans (map_zero _).symm)
  · intro j
    have h₁ : Shape (g (u.core (lift y))).q := ⟨_,_,_,metric0 hd⟩
    have h₂ : Shape (Real.exp (-(2*(lift y).1)) • u.K (lift y) + r • (delta : Tensor R)) :=
      ⟨_,_,_,corrected hd r⟩
    rw [vectorEq,h₁.flux h₂,Pi.zero_apply,LatticeExact.center,map_zero,zero_smul,sub_zero,smul_zero]

theorem momentum_near (u : Atlas s c) :
    ∀ᶠ y in 𝓝 (origin s), Ball s u.t (lift y) ∧ Shape (u.P (lift y)) := by
  filter_upwards [near u,small_root u] with y hd h
  obtain ⟨r,hr,he⟩ := h
  refine ⟨hd,?_⟩
  rw [Atlas.P,solve_trace hd hr he]
  exact ⟨_,_,_,corrected hd r⟩

#print axioms small_root
#print axioms solve_trace
#print axioms momentum_near

end ADM.Quantum.TorusAtlas.Helix
