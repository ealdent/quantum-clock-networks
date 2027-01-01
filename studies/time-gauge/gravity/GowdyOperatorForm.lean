import GowdyOperatorLocal

/-!
# Differentiable matrix elements and the instantaneous sesquilinear form
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq)

def tailFree (x : test) (w : Modes) (N : ℕ) :=
  ∀ i ≥ N, EmptyAt x i ∧ w.val i = origin

theorem free_after (x : test) (w : Modes) : ∃ N, tailFree x w N := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (empty_tail x)
  obtain ⟨m,hm⟩ := w.property
  exact ⟨max n m,fun i hi => ⟨hn _ ((le_max_left _ _).trans hi),hm _ ((le_max_right _ _).trans hi)⟩⟩

def matrixValue (x : test) (w : Modes) (N : ℕ) (F : ℕ → Form) (c : ℕ → ℝ) (m : ℝ) :=
  period * ((2 * (m:ℂ)) * ⟪x.val.val,gen w⟫_ℂ +
    ∑ i ∈ range N, residual x w i (F i) (c i))

theorem matrix_sum {x : test} {w : Modes} {N : ℕ} (h : tailFree x w N)
    (F : ℕ → Form) (c : ℕ → ℝ) (m : ℝ) (hm : HasSum (fun i => (F i).mean - c i) m) :
    HasSum (fun i => ⟪x.val,avgMap (localAct (F i) (c i) w i)⟫_ℂ)
      (matrixValue x w N F c m) := by
  have hr : HasSum (fun i => residual x w i (F i) (c i))
      (∑ i ∈ range N, residual x w i (F i) (c i)) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    rw [mem_range,not_lt] at hi
    exact residual_zero (h i hi).1 (h i hi).2 _ _
  have hu := ((hm.mapL Complex.ofRealCLM).mul_left 2).mul_right ⟪x.val.val,gen w⟫_ℂ
  refine ((hu.add hr).mul_left period).congr_fun fun i => ?_
  symm
  change period * (tracePart (F i) (c i) * ⟪x.val.val,gen w⟫_ℂ + residual x w i (F i) (c i)) =
    ⟪x.val,projected (localAct (F i) (c i) w i)⟫_ℂ
  rw [inner_projected,residual]
  unfold period
  ring

theorem matrix_evaluate {x : test} {w : Modes} {N : ℕ} (h : tailFree x w N)
    (A : Prescription) (m : ℝ) (hm : HasSum (fun i => (A.F i).mean - A.c i) m) :
    ⟪x.val,A.evaluate (packet w)⟫_ℂ = matrixValue x w N A.F A.c m := by
  rw [A.evaluate_packet]
  exact (((A.term_sum w).hasSum.mapL avgMap).mapL (innerSL ℂ x.val)).unique
    (matrix_sum h A.F A.c m hm)

variable {s a t : ℝ}

theorem packet_matrix_deriv (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    {x : test} {w : Modes} {N : ℕ} (h : tailFree x w N) :
    HasDerivAt (fun u => ⟪x.val,motion s a u (packet w)⟫_ℂ)
      (matrixValue x w N (fun i => raw (freq i) s t) (fun i => counter (freq i) t)
        (meanRate s t)) t := by
  have hm := ((meanChange_deriv hs ha ht).ofReal_comp.const_mul 2).mul_const
    ⟪x.val.val,gen w⟫_ℂ
  have hr : HasDerivAt (fun u => ∑ i ∈ range N,
      residual x w i (integrated (freq i) s a u) (integratedCounter (freq i) a u))
      (∑ i ∈ range N, residual x w i (raw (freq i) s t) (counter (freq i) t)) t :=
    HasDerivAt.fun_sum (fun i _ => residual_deriv s ha ht x w i)
  refine ((hm.add hr).const_mul period).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [motion_eq hs ha hu]
  exact matrix_evaluate h (accumulated hs ha hu) (meanChange s a u)
    (integrated_mean_summable hs ha hu).of_abs.hasSum

def rate (s a t : ℝ) (x y : test) : ℂ :=
  deriv (fun u => ⟪x.val,motion s a u y⟫_ℂ) t

theorem rate_series (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) (w : Modes) :
    HasSum (fun i => ⟪x.val,avgMap (rateTerm s t w i)⟫_ℂ) (rate s a t x (packet w)) := by
  obtain ⟨N,h⟩ := free_after x w
  rw [rate,(packet_matrix_deriv hs ha ht h).deriv]
  exact matrix_sum h _ _ _ (mean_summable hs ht).of_abs.hasSum

theorem rate_deriv (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : test) :
    HasDerivAt (fun u => ⟪x.val,motion s a u y⟫_ℂ) (rate s a t x y) t := by
  suffices DifferentiableAt ℝ (fun u => ⟪x.val,motion s a u y⟫_ℂ) t from this.hasDerivAt
  refine test_induction (P := fun v =>
    DifferentiableAt ℝ (fun u => ⟪x.val,motion s a u v⟫_ℂ) t) y ?_ ?_ ?_ ?_
  · intro w
    obtain ⟨N,h⟩ := free_after x w
    exact (packet_matrix_deriv hs ha ht h).differentiableAt
  · simp only [map_zero,inner_zero_right,differentiableAt_const]
  · intro u v hu hv
    simp only [map_add,inner_add_right]
    exact hu.add hv
  · intro c u hu
    simp only [map_smul,inner_smul_right]
    exact hu.const_mul c

#print axioms free_after
#print axioms matrix_sum
#print axioms matrix_evaluate
#print axioms packet_matrix_deriv
#print axioms rate_series
#print axioms rate_deriv
end ADM.Gowdy.Operator
