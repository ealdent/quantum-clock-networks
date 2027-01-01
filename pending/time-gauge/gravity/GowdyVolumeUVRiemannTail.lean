import GowdyVolumeUVRiemannBase

/-! # Uniform truncation error for the inverse-square envelope

The shifted reciprocal-square sum past a positive cutoff is bounded
by the telescoping series with terms `1/n - 1/(n+1)`. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVRiemann
open Filter Finset Set
open scoped Topology
set_option maxHeartbeats 600000

variable {a : ℕ → ℝ} {B : ℝ}

theorem summable (h : ∀ n : ℕ, |a n| ≤ B / ((n:ℝ)+1)^2) : Summable a := by
  have hp : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  apply Summable.of_norm_bounded (hp.mul_left B)
  intro n
  rw [Real.norm_eq_abs, mul_one_div]
  exact h n

private theorem telescope (hB : 0 ≤ B) {x : ℝ} (hx : 0 < x) :
    B / (x+1)^2 ≤ B/x - B/(x+1) := by
  calc
    _ ≤ B / (x*(x+1)) := by
      refine div_le_div_of_nonneg_left hB (by positivity) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by field_simp; ring

theorem remainder (h : ∀ n : ℕ, |a n| ≤ B / ((n:ℝ)+1)^2) {k : ℕ} (hk : 0 < k) :
    |(∑' n, a n) - ∑ n ∈ Finset.range k, a n| ≤ B / k := by
  have hs := summable h
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (h 0)
  rw [← hs.sum_add_tsum_nat_add k, add_sub_cancel_left]
  let r (n : ℕ) := B / ((n+k : ℕ):ℝ)
  have hstep (n : ℕ) : |a (n+k)| ≤ r n - r (n+1) := by
    have hk' : (0:ℝ) < ↑(n+k) := by positivity
    have ht := (h (n+k)).trans (telescope hB hk')
    unfold r
    rw [add_right_comm n 1 k, Nat.cast_add (n+k) 1, Nat.cast_one]
    exact ht
  refine le_of_tendsto ((summable_nat_add_iff k).mpr hs).hasSum.tendsto_sum_nat.abs ?_
  refine Eventually.of_forall fun N => ?_
  calc
    _ ≤ ∑ n ∈ Finset.range N, (r n - r (n+1)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hstep n)
    _ = r 0 - r N := Finset.sum_range_sub' r N
    _ ≤ r 0 := sub_le_self _ (by unfold r; positivity)
    _ = B / k := by simp [r]

theorem tail {V : ℕ → ℕ → ℝ} {C : ℝ} {L m : ℕ}
    (h : ∀ n : ℕ, |V m n| ≤ C * (m:ℝ)^2 / ((n:ℝ)+1)^2)
    (hL : 0 < L) (hm : 0 < m) :
    |(∑' n, V m n) / m - (∑ n ∈ Finset.range (L*m), V m n) / m| ≤ C / L := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [← sub_div, abs_div, abs_of_pos hm']
  refine (div_le_div_of_nonneg_right (remainder h (Nat.mul_pos hL hm)) hm'.le).trans_eq ?_
  rw [Nat.cast_mul]
  field_simp

#print axioms summable
#print axioms remainder
#print axioms tail

end ADM.Gowdy.VolumeUVRiemann
