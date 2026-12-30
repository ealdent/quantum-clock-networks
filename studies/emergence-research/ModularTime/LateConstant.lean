import ModularTime.LateTotal

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def cov (g f : ℝ → ℝ) := mean (fun x => g x * f x)
def halfBand := Icc (1/2:ℝ) 1

theorem cov_test {g : ℝ → ℝ} (c : Continuous g) : Test (cov g) where
  add f h hf hh := by
    simp only [cov,mul_add]
    exact mean_add (c.mul hf) (c.mul hh)
  scale a f := by
    unfold cov
    simp_rw [mul_left_comm (g _) a]
    exact mean_mul _ _
  bound := by
    obtain ⟨M,m⟩ := (show IsCompact halfBand from isCompact_Icc).exists_bound_of_continuousOn c.continuousOn
    refine ⟨|M|+1,by positivity,?_⟩
    intro f hf r w
    apply mean_abs (c.mul hf)
    intro x hx
    rw [abs_mul]
    have n := m x hx
    rw [Real.norm_eq_abs] at n
    exact mul_le_mul (by linarith [le_abs_self M]) (w x hx) (abs_nonneg _) (by positivity)

theorem constant_of_coef {f : ℝ → ℝ} (cf : Continuous f) (q : ∀ j, coef j f = 0) :
    ∀ x ∈ halfBand, f x = mean f := by
  let g := fun x => f x - mean f
  have cg : Continuous g := cf.sub continuous_const
  have z : cov g (fun _ => 1) = 0 := by
    simp only [cov,g,mul_one]
    rw [mean_sub cf continuous_const,mean_const,sub_self]
  have y (j : ℕ) : cov g (tone (freq j)) = 0 := by
    simp only [cov,g,sub_mul]
    rw [mean_sub (cf.mul (tone_cont _)) (continuous_const.mul (tone_cont _)),
      mean_mul,no_tone,mul_zero,sub_zero]
    have a := q j
    unfold coef at a
    linarith
  have e := (cov_test cg).zero z y cg
  intro x hx
  by_contra h
  have w := intervalIntegral.integral_pos (show (1/2:ℝ)<1 by norm_num)
    (cg.mul cg).continuousOn (fun _ _ => mul_self_nonneg _)
    ⟨x,hx,mul_self_pos.mpr (sub_ne_zero.mpr h)⟩
  unfold cov mean at e
  change 0 < ∫ t in (1/2:ℝ)..1, g t * g t at w
  linarith

theorem tone_const {f : ℝ → ℝ} (c : Continuous f) (r : ℝ)
    (h : ∀ x ∈ halfBand, f x = r) : mean f = r := by
  exact le_antisymm
    ((mean_le c continuous_const (fun x u => (h x u).le)).trans_eq (mean_const _))
    ((mean_const r).symm.le.trans (mean_le continuous_const c fun x u => (h x u).ge))

theorem Narrow.represent {z : SeqR} (h : Narrow z) (j : ℕ) :
    ∃ w r b, Ball w b ∧ ∀ x ∈ halfBand,
    tone (freq j) x = r + wave w (shifted z) x := by
  let y : SeqR := fun k => if j = k then 1 else 0
  have b : Ball y ((idx j)^2) := by
    intro k
    unfold y
    split
    · subst k
      rw [abs_one,inv2,← mul_div_assoc,mul_one,div_self (sq_pos_of_pos (idx_pos _)).ne']
    · rw [abs_zero]
      exact mul_nonneg (sq_nonneg _) (inv2_pos k).le
  obtain ⟨w,r,d⟩ := h.solve b
  let f := fun x => tone (freq j) x-wave w (shifted z) x
  have c := wave_cont r.sum (shifted z)
  have e (k : ℕ) : coef k f = 0 := by
    unfold f
    rw [coef_sub _ (tone_cont _) c,d]
    unfold coef y
    rw [orth,sub_self]
  refine ⟨w,mean f,_,r,?_⟩
  intro x hx
  exact sub_eq_iff_eq_add.mp (constant_of_coef ((tone_cont _).sub c) e x hx)

end ModularTime.Alarm

