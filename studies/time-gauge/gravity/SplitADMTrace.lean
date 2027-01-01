import SplitADMLimits

/-!
The integrated trace momentum is linear and generates additive translation
of the metric by the identity. This gives a direct test of whether a
substituted structure function is differentiated at the next bracket.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

namespace Probe

def traceP : E := Expr.total fun i => p i i

theorem trace_value (x : Data) : val x traceP = diag (momentum x) := by
  rw [traceP, val, Expr.value_total]
  rfl

private theorem diag_project (A : Tensor R) : diag (project A) = diag A := by
  unfold diag
  exact Finset.sum_congr rfl fun i _ => by
    rw [project_at, ← two_mul, ← mul_assoc, mul_comm (half R), two_half, one_mul]

theorem trace_change (x : Data) (H Y : Tensor R) :
    avg (pair (slope traceP x false) H + pair (slope traceP x true) Y) = avg (diag Y) := by
  have h := gen_derivative traceP x H Y
  have e (t : ℝ) : gen traceP (x + t • bundle H Y) =
      avg (diag (momentum x)) + t * avg (diag Y) := by
    rw [gen, trace_value, momentum_line]
    have hd : diag (momentum x + t • project Y) =
        diag (momentum x) + t • diag (project Y) := by
      simp only [diag, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]
    rw [hd,diag_project,map_add,map_smul,smul_eq_mul]
  simp only [e] at h
  exact h.unique (by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (avg (diag Y))).const_add (avg (diag (momentum x)))))

theorem trace_q (x : Data) : slope traceP x false = 0 := by
  apply tensor_separates
  intro H
  have h := trace_change x H 0
  rw [pair_zero, add_zero, ← pair_delta, pair_zero] at h
  rw [zero_pair, h]

theorem trace_p (x : Data) : slope traceP x true = delta := by
  apply tensor_separates
  intro Y
  have h := trace_change x 0 Y
  rw [pair_zero, zero_add] at h
  rw [pair_delta, h]

theorem trace_derivative (e : E) (x : Data) :
    HasDerivAt (fun t : ℝ => gen e (x + t • bundle delta 0)) (pb e traceP x) 0 := by
  have h := gen_derivative e x delta 0
  rw [pair_zero, add_zero] at h
  rw [pb_eq, trace_q, trace_p, pair_zero, sub_zero]
  exact h

#print axioms trace_value
#print axioms trace_change
#print axioms trace_q
#print axioms trace_p
#print axioms trace_derivative
end Probe

end ADM.SplitADM
