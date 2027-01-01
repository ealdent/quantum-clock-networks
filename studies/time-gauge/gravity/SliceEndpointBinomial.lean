import SliceEndpointBase

/-! # A uniform coefficient advantage for the inverse cube -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint



theorem c_pos (n : ℕ) : 0 < c n := by
  induction n with
  | zero => rw [c]; norm_num
  | succ n ih => rw [c]; positivity

theorem c_upper (n : ℕ) : c n ≤ (n:ℝ)+1 := by
  induction n with
  | zero => rw [c]; norm_num
  | succ n ih =>
    rw [c,div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem c_lower (n : ℕ) : (n:ℝ)+1 ≤ (c n)^2 := by
  induction n with
  | zero => rw [c]; norm_num
  | succ n ih =>
    rw [c,div_pow,mul_pow,le_div_iff₀ (by positivity)]
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
    linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem c_pair {n k : ℕ} (hk : k ≤ n) :
    Real.sqrt ((n:ℝ)+1) ≤ c k * c (n-k) := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨(mul_pos (c_pos k) (c_pos _)).le,?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul (c_lower k) (c_lower (n-k)) (by positivity) (sq_nonneg _))
  rw [Nat.cast_sub hk]
  have he : (k:ℝ) ≤ n := by exact_mod_cast hk
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem w_nonneg {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) : 0 ≤ w a b n := by
  have ha' := hb.trans ha
  unfold w halfSq
  positivity

theorem g_dominates {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) :
    Real.sqrt ((n:ℝ)+1) * w a b n ≤ g a b n := by
  have ha' := hb.trans ha
  unfold w g
  rw [mul_left_comm,Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (sq_nonneg _)
  intro k hk
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (c_pair (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (by positivity)) (by positivity)

theorem g_nonneg {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) : 0 ≤ g a b n :=
  le_trans (mul_nonneg (Real.sqrt_nonneg _) (w_nonneg hb ha n)) (g_dominates hb ha n)
#print axioms c_pos
#print axioms c_upper
#print axioms c_lower
#print axioms c_pair
#print axioms w_nonneg
#print axioms g_dominates
#print axioms g_nonneg

end Endpoint

end ADM.Slice
