import SliceHardyCompression
import SliceExclusion

/-! # A mobile multiplication observable cannot leave the positive sector invariant -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open Pair Shift MeasureTheory
open scoped BoundedContinuousFunction InnerProduct
variable {t r e : ℝ} {A B : Op H} {f : ℝ → ℝ} {hf : Continuous f}
  {hb : ∃ C : ℝ, ∀ r, |f r| ≤ C}


variable {D : ℝ → Op H} {s : ℝ}

theorem mobile_noncentral (ho : Orbit flow (compress embed A) (fun u => compress embed (D u)))
    (hm : compress embed (D s) ≠ compress embed A) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ u in 𝓝[>] (0:ℝ),
      c * u ≤ ‖compress embed A * compress embed (D u) -
        compress embed (D u) * compress embed A‖ := by
  have hn : ¬ Commute (compress embed A) (flow s) := by
    intro hc
    apply hm
    rw [ho.expressed group,mul_assoc,hc.eq,← mul_assoc,← group.add,neg_add_cancel,
      group.zero,one_mul]
  obtain ⟨c,hc,hf⟩ := group.frequent_of_miss ho.self miss hn
  refine ⟨c,hc,hf.mono ?_⟩
  intro u hu
  simpa only [← ho.expressed group u] using hu

theorem mobile_leaks (ha : IsSelfAdjoint A) (hd : ∀ u, IsSelfAdjoint (D u))
    (hc : ∀ u, Commute A (D u))
    (ho : Orbit flow (compress embed A) (fun u => compress embed (D u)))
    (hm : compress embed (D s) ≠ compress embed A) :
    0 < ‖intrinsic embed A‖ := by
  rw [intrinsic_norm _ ha]
  apply sq_pos_of_ne_zero
  intro hz
  obtain ⟨c,hc',hf⟩ := mobile_noncentral ho hm
  obtain ⟨u,hu,hp⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
  have h := hu.trans (compress_commutator embed ha (hd u) (hc u))
  rw [hz,mul_zero,zero_mul] at h
  exact (mul_pos hc' (show 0 < u from hp)).not_ge h

#print axioms mobile_noncentral
#print axioms mobile_leaks

end Hardy

end ADM.Slice
