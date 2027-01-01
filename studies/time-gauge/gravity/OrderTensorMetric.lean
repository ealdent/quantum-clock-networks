import OrderTensorTransform

/-! # An exact operator comparison at scalar zero -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

theorem translated (c : ℝ) (N : R) (hc : c ≠ 0) :
    translate (tilted c N + M (HJ.curvature N)) (M (HJ.correction c 0)) Complex.I =
      compareOp c N := by
  have unit (A : Op) : A + 0 = A := by module
  have t : tilted c N = gravK N + lin c N := rfl
  have u : Complex.I • br (tilted c N) (M (HJ.correction c 0)) =
      crossOp c N + -M (HJ.curvature N) := by
    rw [t,left_add,smul_add,volume_cross c N hc,crossOp]
  rw [translate,left_add,labels_commute,unit,tilted_second,u,Complex.I_sq,
    compareOp,pairOp,t]
  module

theorem metric_normal (B : Theory) (N : R) : Compares (B.op N) (compareOp B.c N) := by
  have k := free_frame B N
  have hc : B.c ≠ 0 := by
    intro e
    have u := B.wave
    rw [e,mul_zero] at u
    norm_num at u
  rwa [translated _ _ hc] at k

theorem safe_normal (B : Theory) (N : R) {p : Wave} (h : p ∈ safe) : B.op N p ∈ safe :=
  (metric_normal B N).left h

theorem away_compare (B : Theory) (N : R) {p : Wave} (h : p ∈ away) :
    compareOp B.c N p ∈ away := by
  have e := (metric_normal B N).congr safe.zero_mem (away_le_safe h)
    (by rw [zero_sub]; exact away.neg_mem h)
  rw [map_zero,zero_sub] at e
  simpa only [neg_neg] using away.neg_mem e

#print axioms translated
#print axioms metric_normal
#print axioms safe_normal
#print axioms away_compare

end TensorSeries
end Order

end ADM.Quantum.Response
