import YamabeDiagonal

/-! The coordinate stretches give actual Ricci-flat metrics with the
same total volume as δ, before the global conformal rescaling. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

namespace Stretch

variable {s : ℝ} (h : ∀ i, Positive (factor s i))

theorem trace_eq (k : I) : trace (g (sample h)).G k = (g (sample h)).G k k k := by
  unfold trace diag slice
  rw [Finset.sum_eq_single k]
  · intro i _ hi
    exact connection_off h (fun he => hi he.1)
  · simp

theorem d_connection {i j : I} (e : i ≠ j) : chart.d i ((g (sample h)).G j j j) = 0 := by
  have hq : chart.d j (diagonal s j j) =
      (g (sample h)).G j j j * diagonal s j j + (g (sample h)).G j j j * diagonal s j j := by
    have a := (g (sample h)).metric j j j
    rw [sample_q,Finset.sum_eq_single j] at a
    · exact a
    · intro k _ hk
      rw [connection_off h (fun he => hk he.1),zero_mul,zero_mul,add_zero]
    · simp
  have h0 := congrArg (chart.d i) hq
  rw [chart.commute,d_sparse s (fun he => e he.1),map_zero,map_add,Derivation.leibniz,
    d_sparse s (fun he => e he.1),smul_zero,zero_add,smul_eq_mul] at h0
  apply eval_ext
  intro x
  have he := congrArg (eval x) h0
  rw [map_zero,map_add,map_mul,diagonal,if_pos rfl] at he
  rw [map_zero]
  apply (mul_eq_zero.mp _).resolve_left (pos_pow (h j) 2 x).ne'
  linarith

theorem connection_product (k i j : I) :
    act ((g (sample h)).G k) (slice (g (sample h)).G k) i j = trace (g (sample h)).G k * (g (sample h)).G k i j := by
  rw [act,Finset.sum_eq_single k]
  · change (g (sample h)).G k i k * (g (sample h)).G k k j = _
    rw [trace_eq]
    by_cases he : k = i
    · rw [he]
    · rw [connection_off h (fun a => he a.1),connection_off h (i:=i) (j:=j)
          (fun a => he a.1),zero_mul,mul_zero]
  · intro l _ hl
    rw [connection_off h (fun a => hl (a.1.trans a.2).symm),zero_mul]
  · simp

theorem sample_ricci : ricci chart (g (sample h)).G = 0 := by
  funext i j
  simp only [ricci,dT,jac,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,Finset.sum_apply,connection_product,add_sub_cancel_right,trace_eq]
  rw [Finset.sum_eq_single j]
  · by_cases e : i = j
    · rw [e,sub_self]
    · rw [connection_off h (i:=i) (j:=j) (fun he => e he.2),map_zero,d_connection h e,sub_zero]
  · intro k _ hk
    rw [connection_off h (fun he => hk (he.1.trans he.2)),map_zero]
  · simp

theorem sample_unit : UnitMetric (sample h) 0 := by
  refine ⟨by rw [sample_v,product_mean],?_,le_rfl⟩
  rw [Metric.ric,sample_ricci,pair_zero,map_zero]

#print axioms d_connection
#print axioms sample_ricci
#print axioms sample_unit
end Stretch
end ADM.Quantum.Yamabe
