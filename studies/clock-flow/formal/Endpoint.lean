import ClockFlow.Blocks

/-! Vary one block angle. After multiplication by a positive factor
each relevant sublevel set becomes a quadratic interval in cotangent. -/
noncomputable section
namespace ClockFlow.Envelope
open Real
variable {t a b c d e k l m x y z M : ℝ}

theorem loss_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c < π/2) :
    0 < loss a b c :=
  mul_pos (mul_pos (mul_pos (by norm_num) (sine_pos ha (by linarith)))
    (sine_pos hb (by linarith))) (sine_pos hc (by linarith))

theorem score_deficit (t a b c : ℝ) :
    sin t * den t a b c - num t a b c * cos t = loss a b c * cos (a+b+c) := by
  unfold den num
  rw [sin_sub,cos_sub]
  linear_combination loss a b c * cos (a+b+c) * sin_sq_add_cos_sq t

theorem strict_score (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+b+c ≤ t) (ht : t < π/2) : score t a b c < tan t := by
  rw [score,tan_eq_sin_div_cos,div_lt_div_iff₀ (score_pos ha.le hb.le hc.le h ht)
    (cosine_pos (by linarith) ht)]
  exact sub_pos.mp ((score_deficit t a b c).symm ▸
    mul_pos (loss_pos ha hb hc (h.trans_lt ht)) (cosine_pos (by linarith) (h.trans_lt ht)))

theorem quadratic_interval (hk : 0 ≤ k) (a : k*(x^2+1) ≤ l*x+m)
    (b : k*(z^2+1) ≤ l*z+m) (xy : x ≤ y) (yz : y ≤ z) : k*(y^2+1) ≤ l*y+m := by
  rcases le_total (k*(x+y)) l with r|r
  · linarith [mul_le_mul_of_nonneg_left r (sub_nonneg.mpr xy)]
  have f : l ≤ k*(y+z) := r.trans (mul_le_mul_of_nonneg_left (by linarith) hk)
  linarith [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr yz)]

def generalCot (a : ℝ) := cos a / sin a

theorem cot_decreasing (ha : 0 < a) (ab : a ≤ b) (hb : b < π/2) :
    generalCot b ≤ generalCot a := by
  rw [generalCot,generalCot,div_le_div_iff₀ (sine_pos (ha.trans_le ab) hb)
    (sine_pos ha (ab.trans_lt hb))]
  have p := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ab) (by linarith [pi_pos])
  rw [sin_sub] at p
  linarith

def linearTerm (t a b M : ℝ) := 8*sin a*sin b*(cos (t-(a+b))+M*sin (t-(a+b)))
def constantTerm (t a b M : ℝ) := 8*sin a*sin b*(sin (t-(a+b))-M*cos (t-(a+b)))

theorem quadratic_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+b+c ≤ t) (ht : t < π/2) :
    score t a b c ≤ M ↔ (sin t-M*cos t)*(generalCot c^2+1) ≤
      linearTerm t a b M * generalCot c + constantTerm t a b M := by
  have p := sine_pos hc (by linarith)
  have r : generalCot c^2+1 = 1/sin c^2 := by
    rw [generalCot,div_pow]
    field_simp
    linarith [sin_sq_add_cos_sq c]
  rw [score,div_le_iff₀ (score_pos ha.le hb.le hc.le h ht),r]
  unfold num den loss linearTerm generalCot constantTerm
  rw [show t-(a+b+c)=t-(a+b)-c by ring,sin_sub (t-(a+b)) c,cos_sub (t-(a+b)) c]
  field_simp
  constructor <;> intro q <;> linarith

theorem endpoint (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (dc : d ≤ c) (ce : c ≤ e) (he : a+b+e ≤ t) (ht : t < π/2)
    (lo : score t a b d ≤ M) (hi : score t a b e ≤ M) : score t a b c ≤ M := by
  have hc := hd.trans_le dc
  have hp := hc.trans_le ce
  rcases le_total (tan t) M with q|q
  · exact (strict_score ha hb hc (by linarith) ht).le.trans q
  rw [tan_eq_sin_div_cos,le_div_iff₀ (cosine_pos (by linarith) ht)] at q
  rw [quadratic_iff ha hb hd (by linarith) ht] at lo
  rw [quadratic_iff ha hb hp he ht] at hi
  rw [quadratic_iff ha hb hc (by linarith) ht]
  exact quadratic_interval (sub_nonneg.mpr q) hi lo
    (cot_decreasing hc ce (by linarith)) (cot_decreasing hd dc (by linarith))

end ClockFlow.Envelope
