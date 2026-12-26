import ClockFlow.GoldenSeparation

/-! A local overlap bound that counts samples before distortion. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

theorem Ratio.finite_gap (g : Ratio a) (x : ℝ) (w : n*r^2 ≤ 24)
    {i : ℕ} (u : i < n) (v : j < n) (t : i ≠ j) :
    r^2 ≤ 24*|walk a i x-walk a j x| := by
  have p {i j : ℕ} (k : i < n) (l : j < i) :
      r^2 ≤ 24*|walk a i x-walk a j x| := by
    have d : (i:ℝ)*r^2 ≤ 24 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast k.le) (sq_nonneg _)).trans w
    calc
      _ = 1*r^2 := (one_mul _).symm
      _ ≤ i*|walk a i x-walk a j x| * r^2 :=
        mul_le_mul_of_nonneg_right (g.spread x l) (sq_nonneg _)
      _ = i*r^2*|walk a i x-walk a j x| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right d (abs_nonneg _)
  rcases lt_or_gt_of_ne t with l|l
  · rw [abs_sub_comm]
    exact p v l
  exact p u l

theorem Ratio.pack (g : Ratio a) (x : ℝ) (w : n*r^2 ≤ 24)
    (s : Finset ℕ) {l b : ℝ} (k : l ≤ b)
    (a1 : ∀ i ∈ s, i < n ∧ l ≤ walk a i x ∧ walk a i x ≤ b) :
    (s.card:ℝ)*r^2 ≤ r^2+24*(b-l) := by
  induction s using Finset.strongInductionOn generalizing b
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero,zero_mul]
      nlinarith
    obtain ⟨j,t,d⟩ := s.exists_max_image (fun i => walk a i x) h
    have c := a1 j t
    rw [← card_erase_add_one t,Nat.cast_add,Nat.cast_one]
    rcases (s.erase j).eq_empty_or_nonempty with z|z
    · rw [z,card_empty,Nat.cast_zero]
      linarith
    have e (i : ℕ) (p : i ∈ s.erase j) :
        i < n ∧ l ≤ walk a i x ∧ walk a i x ≤ b-r^2/24 := by
      obtain ⟨m,h'⟩ := mem_erase.mp p
      have h1 := a1 i h'
      have v := g.finite_gap x w h1.1 c.1 m
      rw [abs_of_nonpos (sub_nonpos.mpr (d i h'))] at v
      exact ⟨h1.1,h1.2.1,by linarith [c.2.2]⟩
    obtain ⟨i,m⟩ := z
    have p := ih _ (erase_ssubset t) ((e i m).2.1.trans (e i m).2.2) e
    linarith

theorem Ratio.count (g : Ratio a) (x y : ℝ) (w : n*r^2 ≤ 24)
    {d : ℝ} (p : 0 ≤ d) :
    ((range n).filter fun i => |walk a i x-y| ≤ d).card*r^2 ≤ r^2+48*d := by
  have e := g.pack x w ((range n).filter fun i => |walk a i x-y| ≤ d)
    (l := y-d) (b := y+d) (by linarith) (by
      intro i m
      obtain ⟨k,l⟩ := mem_filter.mp m
      rw [abs_le] at l
      exact ⟨mem_range.mp k,by linarith,by linarith⟩)
  linarith

end ClockFlow.Golden
