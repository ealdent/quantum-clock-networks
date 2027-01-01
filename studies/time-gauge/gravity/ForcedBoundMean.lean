import ForcedBase

/-! # Integrated product inequalities for four positive fields

Normalize every field by its own average. Either one or five copies of
the first normalized field suffice here. If the product of the means
were too small, the weighted sum would exceed its own mean everywhere.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem gm_two (a b : ℝ) : a*b ≤ ((a+b)/2)^2 := by
  nlinarith [sq_nonneg (a-b)]

private theorem gm_four (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    a*b*c*d ≤ ((a+b+c+d)/4)^4 := by
  calc
    _ = (a*b)*(c*d) := by ring
    _ ≤ ((a+b)/2)^2 * ((c+d)/2)^2 :=
      mul_le_mul (gm_two _ _) (gm_two _ _) (mul_pos hc hd).le (sq_nonneg _)
    _ = ((a+b)/2 * ((c+d)/2))^2 := (mul_pow _ _ _).symm
    _ ≤ ((((a+b)/2+(c+d)/2)/2)^2)^2 :=
      pow_le_pow_left₀ (by positivity) (gm_two _ _) _
    _ = _ := by rw [show ((a+b)/2+(c+d)/2)/2 = (a+b+c+d)/4 by ring,← pow_mul]

private theorem gm_eight (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    a^5*b*c*d ≤ ((5*a+b+c+d)/8)^8 := by
  calc
    _ = a^4 * (a*b*c*d) := by ring
    _ ≤ a^4 * ((a+b+c+d)/4)^4 :=
      mul_le_mul_of_nonneg_left (gm_four a b c d ha hb hc hd) (by positivity)
    _ = (a*((a+b+c+d)/4))^4 := (mul_pow _ _ _).symm
    _ ≤ (((a+(a+b+c+d)/4)/2)^2)^4 :=
      pow_le_pow_left₀ (by positivity) (gm_two _ _) _
    _ = _ := by rw [show (a+(a+b+c+d)/4)/2 = (5*a+b+c+d)/8 by ring,← pow_mul]

private theorem strict_sum {n : ℕ} (hn : n = 1 ∨ n = 5) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : 1 < a^n*b*c*d) : (n:ℝ)+3 < n*a+b+c+d := by
  rcases hn with rfl | rfl
  · rw [pow_one] at hp
    have e : 1 < (a+b+c+d)/4 := lt_of_pow_lt_pow_left₀ 4 (by positivity)
      ((one_pow 4).trans_lt (hp.trans_le (gm_four a b c d ha hb hc hd)))
    norm_num
    linarith
  · have e : 1 < (5*a+b+c+d)/8 := lt_of_pow_lt_pow_left₀ 8 (by positivity)
      ((one_pow 8).trans_lt (hp.trans_le (gm_eight a b c d ha hb hc hd)))
    norm_num
    linarith

private def ratio (f : R) : R := (avg f)⁻¹ • f

private theorem ratio_eval (f : R) (x : Point) : eval x (ratio f) = eval x f / avg f := by
  rw [ratio,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem ratio_mean {f : R} (hf : 0 < avg f) : avg (ratio f) = 1 := by
  rw [ratio,map_smul,smul_eq_mul,inv_mul_cancel₀ hf.ne']

theorem mean_product {n : ℕ} (hn : n = 1 ∨ n = 5) (v : R) (f : I → R)
    (hv : ∀ x, 0 < eval x v) (hf : ∀ i x, 0 < eval x (f i))
    (hp : ∀ x, 1 ≤ (eval x v)^n * eval x (f 0) * eval x (f 1) * eval x (f 2)) :
    1 ≤ (avg v)^n * avg (f 0) * avg (f 1) * avg (f 2) := by
  have av := avg_pos v hv
  have af (i : I) := avg_pos (f i) (hf i)
  let F := (n:ℝ) • ratio v + ratio (f 0) + ratio (f 1) + ratio (f 2)
  have am : avg F = (n:ℝ)+3 := by
    unfold F
    rw [map_add,map_add,map_add,map_smul,smul_eq_mul,ratio_mean av,ratio_mean (af 0),
      ratio_mean (af 1),ratio_mean (af 2)]
    ring
  by_contra! h
  have he : 0 < avg (F - (avg F) • (1:R)) := by
    apply avg_pos
    intro x
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one,am]
    apply sub_pos.mpr
    unfold F
    rw [map_add,map_add,map_add,map_smul,smul_eq_mul,ratio_eval,ratio_eval,ratio_eval,ratio_eval]
    apply strict_sum hn (div_pos (hv x) av) (div_pos (hf _ x) (af _))
      (div_pos (hf _ x) (af _)) (div_pos (hf _ x) (af _))
    rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm]
    exact (one_lt_div (mul_pos (mul_pos (mul_pos (pow_pos av n) (af 0)) (af 1)) (af 2))).mpr
      (h.trans_le (hp x))
  rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self] at he
  exact lt_irrefl _ he

theorem sum_bound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : 1 ≤ a*b*c*d) : 27 ≤ a*(b+c+d)^3 := by
  have e : 27*b*c*d ≤ (b+c+d)^3 := by
    linear_combination 27/4 * mul_nonneg hd.le (sq_nonneg (b-c)) +
      mul_nonneg (sq_nonneg (b+c-2*d)) (show 0 ≤ b+c+d/4 by positivity)
  linear_combination 27 * hp + mul_le_mul_of_nonneg_left e ha.le

#print axioms mean_product
#print axioms sum_bound
end ADM.Quantum.Forced
