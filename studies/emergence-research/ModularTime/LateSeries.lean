import ModularTime.LateRule
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def idx (j : ℕ) : ℝ := ↑(j+1)
def inv2 (j : ℕ) := 1/(idx j)^2
def gap2 (j k : ℕ) := 1/(idx j - idx k)^2
def freq (j : ℕ) := idx j*(2*π)

@[simp] theorem idx_ge (j : ℕ) : 1 ≤ idx j := by simp [idx]
@[simp] theorem idx_pos (j : ℕ) : 0 < idx j := lt_of_lt_of_le zero_lt_one (idx_ge j)
theorem idx_ne (j : ℕ) : idx j ≠ 0 := (idx_pos j).ne'
theorem idx_gap {j k : ℕ} (h : j ≠ k) : 1 ≤ |idx j - idx k| := by
  simp only [idx,Nat.cast_add,Nat.cast_one]
  rcases lt_or_gt_of_ne h with u|u
  · have e : (j:ℝ)+1 ≤ k := by exact_mod_cast u
    linarith [neg_le_abs ((j:ℝ)+1-(k+1))]
  have e : (k:ℝ)+1 ≤ j := by exact_mod_cast u
  linarith [le_abs_self ((j:ℝ)+1-(k+1))]

@[simp] theorem inv2_pos (j : ℕ) : 0 < inv2 j := one_div_pos.mpr (sq_pos_of_pos (idx_pos j))
theorem inv2_le (j : ℕ) : inv2 j ≤ 1 := by
  apply div_le_self zero_le_one
  nlinarith [idx_ge j]

theorem freq_lo (j : ℕ) : 6.28 * idx j < freq j := by
  unfold freq
  nlinarith [mul_lt_mul_of_pos_right Real.pi_gt_d2 (idx_pos j)]

theorem freq_hi (j : ℕ) : freq j < 6.284 * idx j := by
  unfold freq
  nlinarith [mul_lt_mul_of_pos_right Real.pi_lt_d4 (idx_pos j),idx_pos j]

theorem freq_pos (j : ℕ) : 0 < freq j := by linarith [freq_lo j,idx_pos j]

theorem freq_cos (j : ℕ) : cos (freq j) = 1 := Real.cos_nat_mul_two_pi _
theorem freq_sin (j : ℕ) : sin (freq j) = 0 := by
  nlinarith [Real.sin_sq_add_cos_sq (freq j),freq_cos j]

theorem half_sin (j : ℕ) : sin (freq j/2) = 0 := by
  convert Real.sin_nat_mul_pi (j+1) using 2
  unfold freq idx
  ring

theorem count_inv2 : HasSum inv2 (π^2/6) := by
  unfold inv2 idx
  apply (hasSum_nat_add_iff (f := fun n : ℕ => (1:ℝ)/(n:ℝ)^2) 1).mpr
  simpa using hasSum_zeta_two

theorem inv2_cost : ∑' j, inv2 j ≤ 5/3 := by
  rw [count_inv2.tsum_eq]
  nlinarith [Real.pi_lt_d2,Real.pi_pos]

theorem partial_inv2 (s : Finset ℕ) : ∑ j ∈ s, inv2 j ≤ 5/3 :=
  (count_inv2.summable.sum_le_tsum _ (fun _ _ => (inv2_pos _).le)).trans inv2_cost

theorem partial_gap2 (j : ℕ) (s : Finset ℕ) : ∑ k ∈ s, gap2 j k ≤ 10/3 := by
  classical
  let p (k : ℕ) := j ≤ k
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  have lo : ∑ k ∈ s with ¬p k, gap2 j k ≤ 5/3 := by
    let l := s.filter fun k => ¬ p k
    have f : InjOn (fun k => j-1-k) (l : Set ℕ) := by
      intro a ha b hb w
      have m := (Finset.mem_filter.mp ha).2
      have n := (Finset.mem_filter.mp hb).2
      unfold p at m n
      dsimp only at w
      omega
    have e := partial_inv2 (l.image (fun k => j-1-k))
    rw [Finset.sum_image f] at e
    refine le_trans (Finset.sum_le_sum ?_) e
    intro k hk
    have v := (Finset.mem_filter.mp hk).2
    unfold p at v
    have u : idx j - idx k = idx (j-1-k) := by
      rw [idx,idx,idx,← Nat.cast_sub (by omega)]
      congr 1
      omega
    rw [gap2,inv2,u]
  have hi : ∑ k ∈ s with p k, gap2 j k ≤ 5/3 := by
    let l := s.filter p
    have f : InjOn (fun k => k-j) (l : Set ℕ) := by
      intro a ha b hb w
      have m := (Finset.mem_filter.mp ha).2
      have n := (Finset.mem_filter.mp hb).2
      unfold p at m n
      dsimp only at w
      omega
    have e := hasSum_zeta_two.summable.sum_le_tsum (l.image (fun k => k-j))
      (fun i _ => by positivity)
    rw [Finset.sum_image f,hasSum_zeta_two.tsum_eq] at e
    refine le_trans (Finset.sum_le_sum ?_) (e.trans ?_)
    · intro k hk
      have v := (Finset.mem_filter.mp hk).2
      unfold p at v
      rw [gap2,← neg_sq,neg_sub,idx,idx,Nat.cast_sub v]
      simp
    nlinarith [Real.pi_pos,Real.pi_lt_d2]
  linarith

theorem gap2_nn (j k : ℕ) : 0 ≤ gap2 j k := by unfold gap2; positivity

theorem gap2_sum (j : ℕ) : Summable (gap2 j) :=
  summable_of_sum_le (gap2_nn j) (partial_gap2 j)

theorem gap2_cost (j : ℕ) : ∑' k, gap2 j k ≤ 10/3 :=
  (gap2_sum j).tsum_le_of_sum_le (partial_gap2 j)

end ModularTime.Alarm

