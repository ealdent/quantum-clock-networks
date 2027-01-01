import TensorFormMajorant

/-! # A convergent form including the boundary and a uniform rate on smooth tests -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {z y : ℂ} (v w : Fields J)

def response (z : ℂ) (v w : Fields J) := ∑' i, entry z v w i

theorem bound (hz : 0 ≤ z.re) :
    ‖response z v w‖ ≤ (control v + control w)/2 :=
  (norm_tsum_le_tsum_norm (convergent v w hz).norm).trans
    (((convergent v w hz).norm.tsum_le_tsum (fun i => entry_bound i v w hz)
      (major_sum v w)).trans (major_bound v w))

theorem lipschitz (hz : 0 ≤ z.re) (hy : 0 ≤ y.re) :
    ‖response z v w - response y v w‖ ≤ ‖z-y‖ * ((control v + control w)/2) := by
  have s := convergent v w hz
  have t := convergent v w hy
  have m := (major_sum v w).mul_left ‖z-y‖
  rw [response,response,← s.tsum_sub t]
  apply le_trans (norm_tsum_le_tsum_norm (s.sub t).norm)
  apply le_trans ((s.sub t).norm.tsum_le_tsum (fun j => entry_lip j v w hz hy) m)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (major_bound v w) (norm_nonneg _)

theorem limit : Tendsto (fun z => response z v w) (𝓝[{z : ℂ | 0 ≤ z.re}] 0)
    (𝓝 (response 0 v w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun z : ℂ => ‖z - 0‖ * ((control v+control w)/2))
      (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).norm.mul_const ((control v+control w)/2)
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_
    (h.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz using lipschitz v w hz le_rfl

theorem exact_vector (z : ℂ) (i : Index) :
    response z (vector i) w = symbol z (K i) * (amplitude i w:ℂ) := by
  rw [response,tsum_eq_single i]
  · simp only [entry,amplitude,basis.1,one_mul]
  · intro j hj
    simp only [entry,amplitude,basis.2 hj,zero_mul,Complex.ofReal_zero,mul_zero]

#print axioms bound
#print axioms lipschitz
#print axioms limit
#print axioms exact_vector

end ADM.Quantum.TensorForm
