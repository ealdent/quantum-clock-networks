import ClockFlow.Endpoint

/-! Two closed expressions bound every possible triple of blocks.
The inequalities need only lower bounds on the three angles. -/
noncomputable section
namespace ClockFlow.Envelope
open Real
variable {t a b c x y z : ℝ}

def ceiling (t a b c : ℝ) := max (score t a b c) (score t a b (t-a-b))

theorem swap_first (t x y z : ℝ) : score t x y z = score t y x z := by
  have h : loss x y z = loss y x z := by unfold loss; ring
  simp only [score,num,den,h,add_comm x y]

theorem swap_last (t x y z : ℝ) : score t x y z = score t x z y := by
  have h : loss x y z = loss x z y := by unfold loss; ring
  simp only [score,num,den,h,add_right_comm x y z]

theorem turn (t x y z : ℝ) : score t x y z = score t y z x := by
  rw [swap_first,swap_last]

theorem squeeze_sines (ha : 0 ≤ a) (hx : a ≤ x) (hz : a ≤ z) (h : x+z < π/2) :
    sin a * sin (x+z-a) ≤ sin x * sin z := by
  have p : 0 ≤ sin (x-a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have q : 0 ≤ sin (z-a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have e : sin x*sin z - sin a*sin (x+z-a) = sin (x-a)*sin (z-a) := by
    simp only [sin_sub,sin_add,cos_add]
    linear_combination -(sin x*sin z) * sin_sq_add_cos_sq a
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg p q)

theorem lowest_loss (ha : 0 < a) (ab : a ≤ b) (ax : a ≤ x) (by' : b ≤ y)
    (bz : b ≤ z) (sum : x+y+z=t) (ht : t < π/2) :
    loss a b (t-a-b) ≤ loss x y z := by
  have p := squeeze_sines ha.le ax (ab.trans bz) (by linarith)
  have q := squeeze_sines (ha.le.trans ab) by' (show b ≤ x+z-a by linarith) (by linarith)
  rw [show y+(x+z-a)-b = t-a-b by linarith] at q
  have sa := sine_pos ha (by linarith)
  have sy := sine_pos (by linarith : 0 < y) (by linarith)
  unfold loss
  linear_combination 8*(mul_le_mul_of_nonneg_left p sy.le) + 8*(mul_le_mul_of_nonneg_left q sa.le)

theorem full_score (t x y z : ℝ) (eq : x+y+z=t) :
    score t x y z = (sin t-loss x y z)/cos t := by simp [score,num,den,eq]

theorem full_bound (ha : 0 < a) (ab : a ≤ b) (ax : a ≤ x) (by' : b ≤ y)
    (bz : b ≤ z) (sum : x+y+z=t) (ht : t < π/2) :
    score t x y z ≤ ceiling t a b c := by
  apply le_max_of_le_right
  rw [full_score _ _ _ _ sum,full_score _ _ _ _ (show a+b+(t-a-b)=t by ring)]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (lowest_loss ha ab ax by' bz sum ht) _)
    (cosine_pos (by linarith) ht).le

theorem three_bound (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (ax : a ≤ x)
    (by' : b ≤ y) (cz : c ≤ z) (sum : x+y+z ≤ t) (ht : t < π/2) :
    score t x y z ≤ ceiling t a b c := by
  have hb := ha.trans_le ab
  have hc := hb.trans_le bc
  have bz := bc.trans cz
  have hp : score t a b z ≤ ceiling t a b c :=
    endpoint ha hb hc cz (by linarith : z ≤ t-a-b) (by linarith) ht
      (le_max_left _ _) (le_max_right _ _)
  have hq : score t a y z ≤ ceiling t a b c := by
    rw [swap_last]
    apply endpoint ha (hc.trans_le cz) hb by' (by linarith : y ≤ t-a-z) (by linarith) ht
    · rwa [swap_last]
    · exact full_bound ha ab le_rfl bz (by linarith) (by ring) ht
  rw [turn]
  apply endpoint (hb.trans_le by') (hc.trans_le cz) ha ax
    (by linarith : x ≤ t-y-z) (by linarith) ht
  · rwa [← turn]
  · rw [← turn]
    exact full_bound ha ab (by linarith) by' bz (by ring) ht

theorem strict_ceiling (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (sum : a+b+c ≤ t) (ht : t < π/2) : ceiling t a b c < tan t :=
  max_lt (strict_score ha (ha.trans_le ab) (by linarith) sum ht)
    (strict_score ha (ha.trans_le ab) (by linarith) (by linarith) ht)

end ClockFlow.Envelope
