import EraseComponents

/-! # Conformal response of the trace and reciprocal trace fields -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2048

namespace Erase

open Conformal

theorem Z_trace (f : L) : Z f metricTrace = 2 * f * metricTrace := by
  simp only [metricTrace,diag,map_sum,Z_q,Finset.mul_sum]

theorem Z_inverse (f : L) : Z f metric.w = -(3 * f * metric.w) := by
  have e := congrArg (fun a => Z f a) metric.volume
  simp only [Z_mul,Z_v,Derivation.map_one_eq_zero] at e
  calc
    Z f metric.w =
        (3 * f * metric.v * metric.w + metric.v * Z f metric.w) * metric.w -
        (3 * f * metric.w + Z f metric.w) * (metric.v * metric.w - 1)
        - 3 * f * metric.w := by ring
    _ = _ := by rw [e,metric.volume]; ring

private theorem Z_square_q (f : L) (i j : I) :
    Z f (∑ k, metric.q i k * metric.q j k) =
      4 * f * ∑ k, metric.q i k * metric.q j k := by
  rw [map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Z_mul,Z_q,Z_q]; ring

theorem Z_X_trace (f : L) (j : J) : Z f (X metricTrace j) = f * X metricTrace j := by
  rcases j with _ | ⟨i,k⟩
  · rw [X_trace_zero,map_zero,mul_zero]
  have sub (a b : L) : Z f (a-b) = Z f a - Z f b := by
    calc
      _ = Z f (a-b) + Z f b - Z f b := by ring
      _ = _ := by rw [← map_add,show a-b+b=a by ring]
  rw [X_trace,Z_mul,Z_inverse,sub,Z_square_q,Z_mul,Z_mul,
    show Z f (half L) = 0 from Z_const f _,Z_trace,Z_q]
  ring

theorem Z_X_ratio (f : L) (j : J) :
    Z f (X (metricTrace * metric.w) j) = -(2 * f * X (metricTrace * metric.w) j) := by
  rw [X_ratio,pow_two]
  simp only [map_add,Z_mul,Z_trace,Z_const,Z_inverse,Z_base,Z_X_trace]
  ring

theorem Z_ratio (f : L) : Z f (metricTrace * metric.w) = -(f * (metricTrace * metric.w)) := by
  rw [Z_mul,Z_trace,Z_inverse]
  ring


#print axioms Z_trace
#print axioms Z_inverse
#print axioms Z_X_trace
#print axioms Z_X_ratio
#print axioms Z_ratio
end Erase
end ADM.Quantum.NormalField
