import SliceEndpointBinomial

/-! # Uniform comparison of the positive Taylor coefficients -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint



variable {a b A B : ℝ}

theorem g_lower (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) :
    halfSq a b * a^n ≤ g a b n := by
  have ha' := hb.trans ha
  have hw : halfSq a b * a^n ≤ w a b n := by
    unfold w
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := Finset.single_le_sum (s:=Finset.range (n+1))
      (f:=fun k => a^k*b^(n-k)) (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simpa using hh
  have hs : 1 ≤ Real.sqrt ((n:ℝ)+1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact hw.trans ((le_mul_of_one_le_left (w_nonneg hb ha n) hs).trans (g_dominates hb ha n))

theorem g_mono (hb : 0 ≤ b) (ha : b ≤ a) (h₁ : a ≤ A) (h₂ : b ≤ B)
    (h₃ : a-b ≤ A-B) (n : ℕ) : g a b n ≤ g A B n := by
  have ha' := hb.trans ha
  refine mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ (a-b)/2)
      (by linarith : (a-b)/2 ≤ (A-B)/2) 2) (Finset.sum_le_sum ?_) ?_ (sq_nonneg _)
  · intro k _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha' h₁ _)
      (mul_pos (c_pos k) (c_pos _)).le) (pow_le_pow_left₀ hb h₂ _) (by positivity)
      (mul_nonneg (mul_pos (c_pos k) (c_pos _)).le (pow_nonneg (ha'.trans h₁) k))
  · apply Finset.sum_nonneg
    intro k _
    have hk := c_pos k
    have := c_pos (n-k)
    positivity

theorem w_le_g (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) : w a b n ≤ g a b n := by
  have hs : 1 ≤ Real.sqrt ((n:ℝ)+1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (le_mul_of_one_le_left (w_nonneg hb ha n) hs).trans (g_dominates hb ha n)

theorem d_nonpos (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) : d a b (n+1) ≤ 0 := by
  cases n with
  | zero => rw [d]; linarith
  | succ n =>
    rw [d]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (g_nonneg hb ha n)) (by positivity)

theorem d_abs_le (hb : 0 ≤ b) (ha : b ≤ a) (h₁ : a ≤ A) (h₂ : b ≤ B)
    (h₃ : a-b ≤ A-B) (n : ℕ) : |d a b n| ≤ |d A B n| := by
  have h₄ := hb.trans h₂
  have h₅ : B ≤ A := by linarith
  cases n with
  | zero => simp only [d,le_refl]
  | succ n =>
    rw [abs_of_nonpos (d_nonpos hb ha n),abs_of_nonpos (d_nonpos h₄ h₅ n),neg_le_neg_iff]
    cases n with
    | zero => simp only [d]; linarith
    | succ n => rw [d,d]; exact div_le_div_of_nonneg_right (neg_le_neg
        (g_mono hb ha h₁ h₂ h₃ n)) (by positivity)
#print axioms g_lower
#print axioms g_mono
#print axioms w_le_g
#print axioms d_nonpos
#print axioms d_abs_le

end Endpoint

end ADM.Slice
