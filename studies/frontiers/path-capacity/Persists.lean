import Frontiers.path_capacity.extensions.Movement

/-! Compare finite entropy increments by the tangent inequality for -x log x.
This bypasses differentiating a family of optimizers. -/
namespace PathCode
open Real
noncomputable section

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    negMulLog x - negMulLog y ≤ -(log y + 1)*(x-y) := by
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at h
  unfold negMulLog
  linarith

theorem secant {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (p : a+b = u+v) :
    negMulLog u + negMulLog v - (negMulLog a + negMulLog b) ≤
      (u-a)*(log b - log a) := by
  have d : v-b = -(u-a) := by linarith
  have e := tangent hv hb
  rw [d] at e
  linarith [tangent hu ha]

theorem log_24 : 3.1 ≤ log 24 := by
  have z := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)
  rw [show (24:ℝ) = 2^4*(3/2) by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow]
  norm_num at z ⊢
  linarith [two_log.1]

variable {x y : ℝ}

theorem steep (h : valid x) : 3.1 ≤ log (top x) - log (bot x) := by
  obtain ⟨a,b⟩ := bot_box h
  have d := (top_box h).1
  have p : 0 < bot x := by linarith
  rw [← log_div (by linarith) p.ne']
  exact log_24.trans (log_le_log (by norm_num) ((le_div_iff₀ p).mpr (by linarith)))

theorem shallow (h : valid x) : log ((1+x)/2) - log ((1-x)/2) ≤ 0.304 := by
  have u := h.upper
  have l := h.1
  have a : 0 < (1+x)/2 := by linarith
  have b : 0 < (1-x)/2 := by linarith
  rw [← log_div a.ne' b.ne']
  apply le_trans (log_le_sub_one_of_pos (div_pos a b))
  rw [sub_le_iff_le_add,div_le_iff₀ b]
  linarith

theorem path_gain (h : valid x) (g : valid y) (e : x ≤ y) :
    0.279 * (y-x) ≤ pathInfo x - pathInfo y := by
  have u := mul_le_mul (movement h g e) (steep h) (by norm_num)
    (le_trans (by linarith : 0 ≤ 0.09*(y-x)) (movement h g e))
  have v := secant (a:=bot x) (b:=top x) (u:=bot y) (v:=top y)
    (by linarith [(bot_box h).1]) (by linarith [(top_box h).1])
    (by linarith [(bot_box g).1]) (by linarith [(top_box g).1])
    ((even_sum x).trans (even_sum y).symm)
  unfold pathInfo
  linarith

theorem pair_gain (h : valid x) (g : valid y) (e : x ≤ y) :
    pairInfo x - pairInfo y ≤ 0.152 * (y-x) := by
  have a := h.1
  have b := g.1
  have c := g.upper
  have v := secant (a:=(1-y)/2) (b:=(1+y)/2) (u:=(1-x)/2) (v:=(1+x)/2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
  have u := mul_le_mul_of_nonneg_left (shallow g) (by linarith : 0 ≤ (1-x)/2-(1-y)/2)
  unfold pairInfo
  simp_rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,show 1-(1-x)/2=(1+x)/2 by ring,
    show 1-(1-y)/2=(1+y)/2 by ring]
  linarith

theorem widens (h : valid x) (g : valid y) (e : x ≤ y) :
    (pathInfo y - pairInfo y) + (y-x)/8 ≤ pathInfo x - pairInfo x := by
  linarith [path_gain h g e,pair_gain h g e]

theorem persists (h : valid x) :
    pairInfo x + 3/10^13 + (far-x)/8 < pathInfo x := by
  have w := widens h far_valid h.2
  have u : pairInfo far = two := binary_value
  have t : pathInfo far = three := rfl
  linarith [advantage]

end
end PathCode
