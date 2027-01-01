import ModularTime.AreaDateSphere

/-! The endpoint angle is controlled by n times the sum of squared chord lengths.
The finite partition error in this test vanishes at fixed action as n increases. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℕ → E}
    {n : ℕ} {a : ℝ}

def polygon (n : ℕ) (u : ℕ → E) := (n:ℝ)*∑ i ∈ range n, ‖u i-u (i+1)‖^2

theorem chain (hn : ∀ i ≤ n, ‖u i‖ = 1) :
    distAngle (u 0) (u n) ≤ ∑ i ∈ range n, distAngle (u i) (u (i+1)) := by
  induction n with
  | zero =>
    simp [distAngle,real_inner_self_eq_norm_sq,hn 0 le_rfl]
  | succ n ih =>
    rw [sum_range_succ]
    exact (triangle (hn 0 (Nat.zero_le _)) (hn n (Nat.le_succ n)) (hn _ le_rfl)).trans
      (add_le_add_right (ih (fun i hi => hn i (hi.trans (Nat.le_succ n)))) _)

theorem chain_square (hn : ∀ i ≤ n, ‖u i‖ = 1) :
    distAngle (u 0) (u n)^2 ≤
      n * ∑ i ∈ range n, distAngle (u i) (u (i+1))^2 := by
  refine (pow_le_pow_left₀ (show 0 ≤ distAngle (u 0) (u n) from arccos_nonneg _)
    (chain hn) 2).trans ?_
  simpa only [one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ))
      (fun i => distAngle (u i) (u (i+1)))

theorem polygon_bound (hn : ∀ i ≤ n, ‖u i‖ = 1) (h : polygon n u ≤ a) :
    (4*n-a)*distAngle (u 0) (u n)^2 ≤ 4*n*a := by
  have hp : 0 ≤ a := le_trans (by unfold polygon; positivity) h
  rcases le_total (4*(n:ℝ)) a with h0|h0
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h0) (sq_nonneg _)).trans
      (by positivity)
  let f (i : ℕ) := distAngle (u i) (u (i+1))
  have hs (i : ℕ) (hi : i ∈ range n) : (4*n-a)*(f i)^2 ≤ 4*n*‖u i-u (i+1)‖^2 := by
    have hi' := mem_range.mp hi
    have hd : (n:ℝ)*‖u i-u (i+1)‖^2 ≤ a :=
      (mul_le_mul_of_nonneg_left (single_le_sum
        (f:=fun j => ‖u j-u (j+1)‖^2) (fun j _ => sq_nonneg _) hi) (by positivity)).trans h
    have ht := chord_bound (hn i hi'.le) (hn _ hi')
    unfold f
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (distAngle (u i) (u (i+1)))),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)]
  have hh := sum_le_sum hs
  rw [← mul_sum,← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (chain_square hn) (sub_nonneg.mpr h0)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans ?_
  unfold polygon at h
  rw [mul_left_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem fine_partitions {d a : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℕ, 0 < n → (4*n-a)*d^2 ≤ 4*n*a) : d^2 ≤ a := by
  by_contra! ht
  have hp := sub_pos.mpr ht
  obtain ⟨n,hn⟩ := exists_nat_gt (a*d^2/(4*(d^2-a)))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hh := h n (by exact_mod_cast hn')
  have hm := (div_lt_iff₀ (by positivity : 0 < 4*(d^2-a))).mp hn
  linarith only [hm,hh]

end ModularTime.Gowdy.HistoryReader.Date
