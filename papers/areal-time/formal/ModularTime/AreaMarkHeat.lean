import ModularTime.AreaBlockRisk

/-! A lower comparison uses the heat of the reference input alone.
Visit counts average the two laws. This matters when the second
preparation is only admissible as a rare conditional state. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Real
set_option maxHeartbeats 900000
variable {p q x y k h g j R m B a e : ℝ}

/-- Per record, x,y count conditional visits and h is heat under
the first alternative. The factor two is an absolute constant. -/
theorem first_only (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (hj : 0 < j) (hr : 0 ≤ R)
    (hs : comparison m B R j a e g (x+y) h k) :
    comparison m B R j a e g ((p*x+q*y)/2) (p*h) (min p q*k/2) := by
  have hn := le_min hp hq
  have hm : min p q*(x+y) ≤ p*x+q*y := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hy)
  unfold comparison at *
  split_ifs at * with h1 h2
  · linarith only [mul_le_mul_of_nonneg_left hs hn,mul_le_mul_of_nonneg_right hm (sq_nonneg g)]
  · have hu : 0 ≤ R*h/j*g^2 := by positivity
    have hb : p*(R*h/j*g^2) = R*(p*h)/j*g^2 := by ring
    linarith only [mul_le_mul_of_nonneg_left hs hn,
      mul_le_mul_of_nonneg_right (min_le_left p q) hu,hb,mul_nonneg hp hu]
  · have hu := mul_le_mul_of_nonneg_left hs (sq_nonneg (min p q))
    have hv := mul_le_mul (min_le_left p q) hm (mul_nonneg hn (add_nonneg hx hy)) hp
    have ht := mul_le_mul_of_nonneg_right hv (mul_nonneg hh (sq_nonneg g))
    have hd : 0 ≤ p*h*((p*x+q*y)/2)*g^2 := by positivity
    linarith only [hu,ht,hd]

/-- The mixed local comparison only needs the second visit in
combination with the first heat. -/
theorem first_cross (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (hk : k^2*j ≤ h*y*g^2) :
    (min p q*k/2)^2*j ≤ p*h*((p*x+q*y)/2)*g^2 := by
  have hn := le_min hp hq
  have hm : min p q ^ 2 ≤ p*q := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hn hp
  have h0 : 0 ≤ p^2*h*x*g^2 := by positivity
  have h1 : 0 ≤ p*q*h*y*g^2 := by positivity
  linarith only [h0,h1,mul_le_mul_of_nonneg_left hk (sq_nonneg (min p q)),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ h*y*g^2 by positivity)]

/-- The apparent increase in the critical logarithm from replacing
E by E/q is uniformly bounded after multiplying by q. -/
theorem rare_log (hq : 0 < q) (h1 : q ≤ 1) (ha : 0 < a) :
    q*log a ≤ q*log (a/q) ∧ q*log (a/q) ≤ q*log a+1 := by
  have he : log (a/q) = log a + log (1/q) := by
    rw [log_div ha.ne' hq.ne',one_div,log_inv,sub_eq_add_neg]
  have h0 : 1 ≤ 1/q := (one_le_div hq).mpr h1
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < 1/q)) hq.le
  rw [he]
  have hd : q*(1/q) = 1 := mul_div_cancel₀ 1 hq.ne'
  exact ⟨by linarith only [mul_nonneg hq.le (log_nonneg h0)],by linarith only [hu,hd,hq]⟩

end ModularTime.Gowdy.Design.Charge
