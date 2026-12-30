import ModularTime.LateConstant

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def base (a : ℝ) (j : ℕ) := -coef j (tone a)

variable {z : SeqR} {a : ℝ}

theorem Small.numerator (h : Small a) (j : ℕ) :
    0.488*a ≤ sin a - sin (a/2)*cos (freq j/2) ∧
    sin a - sin (a/2)*cos (freq j/2) ≤ 1.5*a := by
  have m : |sin (a/2)*cos (freq j/2)| ≤ a/2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ?_
    exact abs_sin_le_abs.trans_eq (abs_of_pos (by linarith [h.pos]))
  have k := sharp_sin h.pos.le h.size
  exact ⟨by linarith [(abs_le.mp m).2],by linarith [(abs_le.mp m).1,sin_le h.pos.le]⟩

theorem Small.denom (h : Small a) (j : ℕ) :
    39*idx j^2 ≤ (freq j)^2-a^2 ∧ (freq j)^2-a^2 ≤ 39.5*idx j^2 := by
  have z : (1:ℝ) ≤ idx j^2 := by nlinarith [idx_ge j]
  have v := pow_le_pow_left₀ (show 0 ≤ 6.28*idx j by have := idx_pos j; positivity)
     (freq_lo j).le 2
  have w := pow_le_pow_left₀ (freq_pos j).le (freq_hi j).le 2
  constructor <;> nlinarith [h.size,h.pos,sq_nonneg a]

theorem Small.base_eq (h : Small a) (j : ℕ) :
    base a j = 4*a*(sin a-sin (a/2)*cos (freq j/2)) / ((freq j)^2-a^2) := by
  rw [base,coef_tone j a h.pos (by linarith [h.size,freq_lo j,idx_ge j]),
    show (a+freq j)*(a-freq j) = -((freq j)^2-a^2) by ring,div_neg,neg_neg]

theorem Small.bounds (h : Small a) (j : ℕ) :
    0.049*a^2*inv2 j ≤ base a j ∧ base a j ≤ 0.16*a^2*inv2 j := by
  have t := idx_pos j
  have g := sq_pos_of_pos t
  have p := h.pos
  obtain ⟨l,u⟩ := h.denom j
  obtain ⟨f,t'⟩ := h.numerator j
  have s : 0 < (freq j)^2-a^2 := by linarith
  have e := mul_le_mul_of_nonneg_left f p.le
  have r := mul_le_mul_of_nonneg_left t' p.le
  rw [h.base_eq,inv2,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ g s,div_le_div_iff₀ s g]
  constructor
  · linarith [mul_le_mul_of_nonneg_left u (sq_nonneg a),
      mul_le_mul_of_nonneg_left e g.le,mul_nonneg (sq_nonneg a) g.le]
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg a),
      mul_le_mul_of_nonneg_left r g.le,mul_nonneg (sq_nonneg a) g.le]

theorem Small.base_ball (h : Small a) : Ball (base a) (0.16*a^2) := by
  intro j
  have q := h.bounds j
  have v : 0 ≤ base a j := (mul_nonneg (by positivity) (inv2_pos _).le).trans q.1
  rw [abs_of_nonneg v]
  exact q.2

def test (a : ℝ) (z w : SeqR) (x : ℝ) := tone a x + wave w (shifted z) x

structure Weights (a : ℝ) (z w : SeqR) : Prop where
  bound : Ball w (0.21*a^2)
  positive : ∀ j, 0 < w j
  same : ∀ x ∈ halfBand, test a z w x = mean (test a z w)

theorem Small.weights (h : Small a) (g : Narrow z) : ∃ w, Weights a z w := by
  obtain ⟨w,y,k⟩ := g.solve h.base_ball
  have s := y.mono (show (32/25)*(0.16*a^2) ≤ 0.21*a^2 by nlinarith [sq_nonneg a])
  refine ⟨w,s,?_,?_⟩
  · intro j
    have q := g.error y j
    have e := k j
    rw [g.identity y] at e
    have u := mul_pos (sq_pos_of_pos h.pos) (inv2_pos j)
    linarith [(h.bounds j).1,(abs_le.mp q).2]
  refine constant_of_coef ((tone_cont _).add (wave_cont y.sum _)) ?_
  intro j
  unfold test
  rw [coef_add _ (tone_cont _) (wave_cont y.sum _),k,base,add_neg_cancel]

end ModularTime.Alarm

