import SliceAccuracyRegular
import SliceAccuracyCompression
import SliceAccuracyVariance

/-! # One square root per group of characteristic speeds -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}

/-- One recovery of separated outcomes costs at most a square root in
operator norm. The constant depends on the reading gap. -/
theorem separated (h : spreadRow S r ∈ Controlled R k) (hi : i ∈ S) (hj : j ∈ S)
    (hne : r i ≠ r j) : pick i j ∈ Controlled R (k+1) := by
  obtain ⟨C,hC,hv⟩ := control_iff.mp h
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine ⟨Real.sqrt C / |r i - r j|, by positivity,?_⟩
  intro D t ht hu hf
  rw [cost_step] at hf
  have he := hv D (t^2) (sq_pos_of_pos ht) (pow_le_one₀ ht.le hu) hf
  rw [spreadRow,action_err D.total,err] at he
  have hb := subset_tight D.self D.pos D.total S r hi hj
  have hm := hb.trans (Real.sqrt_le_sqrt he)
  rw [Real.sqrt_mul hC.le,Real.sqrt_sq ht.le] at hm
  rw [action_pick,div_mul_eq_mul_div]
  exact (le_div_iff₀ hd).mpr (by rwa [mul_comm])

theorem LocalControl.restrict (h : LocalControl (Controlled R k) S r a b)
    (hTS : T ⊆ S) (ho : ∀ i ∈ T, ∀ j ∉ T, pick i j ∈ Controlled R k) :
    LocalControl (Controlled R k) T r a b := by
  filter_upwards [h] with t ht
  exact compression hTS ho ht

theorem LocalControl.weaken (h : LocalControl (Controlled R k) S r a b) (hle : k ≤ n) :
    LocalControl (Controlled R n) S r a b :=
  Filter.Eventually.mono h (fun _ ht => raise_le hle ht)
#print axioms separated
#print axioms LocalControl.restrict
#print axioms LocalControl.weaken

end Accuracy

end ADM.Slice
