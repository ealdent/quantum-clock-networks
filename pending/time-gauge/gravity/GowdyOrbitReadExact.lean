import GowdyOrbitReadRigidity
import GowdyOrbitLimit

/-! # Exact determination of profile shape at one nonzero amplitude -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open ArealLabel Physical
open scoped ContDiff InnerProductSpace
variable {u v : ℝ → ℝ} {s r : ℝ}
variable (hs : 0 < s) (hu : ContDiff ℝ 1 u) (pu : Function.Periodic u (2*Real.pi))
  (hv : ContDiff ℝ 1 v) (pv : Function.Periodic v (2*Real.pi))

include hs hu pu in
theorem finite_label :
    Summable (fun i => pCos s u i ^ 2 + pSin s u i ^ 2) := by
  obtain ⟨_,_,h⟩ := bounded hs hu pu
  exact OrbitLimit.summable_of_budget h

include hs hu pu hv pv
theorem same_ray (hr : r ≠ 0) :
    ‖⟪full s v r,full s u r⟫_ℂ‖^2 = 1 ↔ Equivalent u v := by
  constructor
  · intro he
    by_contra h
    have hh : ∀ t : ℝ, ‖⟪full s v t,full s u t⟫_ℂ‖^2 = 1 :=
      propagate (finite_label hs hv pv) (finite_label hs hu pu) hr he
    have ht := full_separated hs hu pu hv pv h
    simp only [hh] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  intro he
  rw [full_eq hs hu pu hv pv he,inner_self_eq_norm_sq_to_K,full_unit]
  simp

theorem false_positive (hr : r ≠ 0) (he : ¬ Equivalent u v) :
    ‖⟪full s v r,full s u r⟫_ℂ‖^2 < 1 := by
  have hl := norm_inner_le_norm (𝕜:=ℂ) (full s v r) (full s u r)
  rw [full_unit,full_unit,one_mul] at hl
  have hn := mt (same_ray hs hu pu hv pv hr).mp he
  exact lt_of_le_of_ne (pow_le_one₀ (norm_nonneg _) hl) hn

#print axioms finite_label
#print axioms same_ray
#print axioms false_positive

end ADM.Gowdy.OrbitRead
