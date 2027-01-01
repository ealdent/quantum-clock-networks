import ModularTime.AreaFreeCenter

/-! The correction from unit normalization is uniform even if the
weight of an unexcited branch approaches zero. Here C ≥ 1 is the
reciprocal of that weight. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set Finset
set_option maxHeartbeats 1700000

def den (C m : ℝ) := C-(C-1)*m
def atten (C m : ℝ) := 1-m/den C m

variable {C m b j u r v η : ℝ}

theorem den_ge (hc : 1 ≤ C) (hm : m ≤ 1) : 1 ≤ den C m := by
  unfold den
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hm)]

theorem den_compare (hc : 1 ≤ C) (_hb : 0 ≤ b) (hl : b ≤ m) (hm : m ≤ 1/2) :
    b*den C b ≤ m*den C m := by
  have h : 0 ≤ 1-b-m := by linarith only [hl,hm]
  unfold den
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) h) (sub_nonneg.mpr hl),hl]

theorem atten_range (hc : 1 ≤ C) (h0 : 0 ≤ m) (hm : m ≤ 1/2) :
    1/2 ≤ atten C m ∧ atten C m ≤ 1 := by
  have hd := den_ge hc (show m ≤ 1 by linarith only [hm])
  have h1 := div_le_self h0 hd
  have h2 := div_nonneg h0 (zero_le_one.trans hd)
  unfold atten
  constructor <;> linarith only [h1,h2,hm]

theorem variance_estimate (hc : 1 ≤ C) (hb : 0 ≤ b) (hl : b ≤ m) (hm : m ≤ 1/2)
    (hi : 0 < j) (hj : j ≤ den C b) (hu : m ≤ u) (he : 0 ≤ η)
    (hr : r ≤ (1+η)*b) :
    r-u^2/j ≤ b*((1+2*η)*atten C m) := by
  have h0 := hb.trans hl
  have hp := zero_lt_one.trans_le (den_ge hc (show m ≤ 1 by linarith only [hm]))
  have h1 : b*(m/den C m) ≤ m^2/den C b := by
    rw [← mul_div_assoc,div_le_div_iff₀ hp (hi.trans_le hj)]
    linarith only [mul_le_mul_of_nonneg_left (den_compare hc hb hl hm) h0]
  have h2 := (h1.trans (div_le_div_of_nonneg_left (sq_nonneg _) hi hj)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hu 2) hi.le)
  have h3 := mul_le_mul_of_nonneg_left (atten_range hc h0 hm).1 (mul_nonneg he hb)
  unfold atten at *
  linarith only [h2,hr,h3]

variable {ι : Type*} [Fintype ι] {f w g q : ι → ℝ}

theorem weight_sums (hw : ∀ i, 0 < w i) (hw' : ∀ i, w i ≤ 1)
    (hn : ∑ i, f i^2 = 1) (hg : ∀ i, 0 ≤ g i)
    (hi : ∀ i, 1/w i ≤ den C (q i))
    (hs : ∀ i, g i^2/w i ≤ (1+η)*q i) :
    (0 < inverse w f ∧ inverse w f ≤ den C (moment q f)) ∧
      moment g f ≤ tilted w g f ∧ weightedSq w g f ≤ (1+η)*moment q f := by
  constructor
  · constructor
    · have h : ∑ i, f i^2 ≤ inverse w f := sum_le_sum
        (fun i _ => le_div_self (sq_nonneg _) (hw i) (hw' i))
      exact zero_lt_one.trans_le (hn.symm.le.trans h)
    calc
      _ ≤ ∑ i, den C (q i)*f i^2 := sum_le_sum (fun i _ => by
        simpa only [one_mul,div_eq_mul_inv,mul_comm (f i^2)] using
          mul_le_mul_of_nonneg_right (hi i) (sq_nonneg (f i)))
      _ = den C (moment q f) := by
        simp only [den,sub_mul C ((C-1)*_),mul_assoc (C-1),sum_sub_distrib,← mul_sum,hn,mul_one,moment]
  · constructor
    · exact sum_le_sum fun i _ => le_div_self (mul_nonneg (hg i) (sq_nonneg _)) (hw i) (hw' i)
    unfold weightedSq moment
    rw [mul_sum]
    refine sum_le_sum ?_
    intro i _
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

theorem corrected_speed (hw : ∀ i, 0 < w i) (hw' : ∀ i, w i ≤ 1)
    (hn : ∑ i, f i^2 = 1) (hg : ∀ i, 0 ≤ g i)
    (hi : ∀ i, 1/w i ≤ den C (q i))
    (hs : ∀ i, g i^2/w i ≤ (1+η)*q i) (hc : 1 ≤ C) (he : 0 ≤ η)
    (hq : ∀ i, q i ∈ Icc 0 (g i)) (hm : moment g f ≤ 1/2)
    {v : ι → ℝ} (ht : ∑ i, f i*v i = 0) :
    change g f v ^ 2 ≤ moment q f*((1+2*η)*atten C (moment g f))*moment w v := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := weight_sums hw hw' hn hg hi hs
  have h0 : 0 ≤ moment q f := sum_nonneg (fun i _ => mul_nonneg (hq i).1 (sq_nonneg _))
  have hl : moment q f ≤ moment g f :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq i).2 (sq_nonneg _)
  exact (tangent hw ht g h1).trans (mul_le_mul_of_nonneg_right
    (variance_estimate hc h0 hl hm h1 h2 h3 he h4)
    (sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))))

end ModularTime.Gowdy.Window
