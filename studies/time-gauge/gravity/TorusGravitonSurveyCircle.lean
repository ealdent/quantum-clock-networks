import TorusGravitonSurveyBase
import TorusGravitonSampleDecoder

/-! # The common disk transformation is determined by three samples
of a nondegenerate circle. The competing radius need not be known. -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open scoped Classical Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

theorem abs_tanh (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos _),
    div_lt_iff₀ (Real.cosh_pos _),one_mul,abs_lt]
  have h := Real.sinh_lt_cosh (-x)
  rw [Real.sinh_neg,Real.cosh_neg] at h
  exact ⟨by linarith,Real.sinh_lt_cosh _⟩

theorem tanh_injective : Function.Injective Real.tanh :=
  fun _ _ h => Sample.signal_anti.injective (congrArg Neg.neg h)

theorem mob_den {b : ℝ} (hb : |b| < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - (b:ℂ) * z ≠ 0 := by
  have h : ‖(b:ℂ) * z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hb hz.le
  exact sub_ne_zero.mpr fun he => h.ne (by rw [← he,norm_one])

theorem profile_continuous : ContinuousOn
    (fun p : ℝ × ℝ × ℂ => profile p.1 p.2.1 p.2.2) {p | ‖p.2.2‖ = 1} := by
  have hc : Continuous Real.tanh := continuous_iff_continuousAt.mpr
    fun x => (Sample.tanh_derivative x).continuousAt
  have h₁ : Continuous (fun p : ℝ × ℝ × ℂ => (Real.tanh p.1:ℂ) * p.2.2) :=
    (Complex.continuous_ofReal.comp (hc.comp continuous_fst)).mul
      (continuous_snd.comp continuous_snd)
  have h₂ : Continuous (fun p : ℝ × ℝ × ℂ => (Real.tanh p.2.1:ℂ)) :=
    Complex.continuous_ofReal.comp (hc.comp (continuous_fst.comp continuous_snd))
  unfold profile mob
  refine (h₁.sub h₂).continuousOn.div₀
    (continuous_const.sub (h₂.mul h₁)).continuousOn fun p hp => mob_den (abs_tanh _) ?_
  change ‖p.2.2‖ = 1 at hp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hp,mul_one]
  exact abs_tanh _

private theorem left_ne {b d : ℝ} (hb : |b| < 1) (hd : |d| < 1) :
    1-b*d ≠ 0 := by
  have h : |b*d| < 1 := by
    rw [abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hb hd.le
  exact (sub_pos.mpr ((le_abs_self _).trans_lt h)).ne'

/-- Compare two disk coordinates without dividing by any unknown
parameter difference or by any sample. -/
private theorem crossing {b d : ℝ} (hb : |b| < 1) (hd : |d| < 1) {w z : ℂ}
    (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) (he : mob b w = mob d z) :
    (((1-b*d:ℝ):ℂ) + ((d-b:ℝ):ℂ)*w)*z = ((d-b:ℝ):ℂ) + ((1-b*d:ℝ):ℂ)*w := by
  have h := (div_eq_div_iff (mob_den hb hw) (mob_den hd hz)).mp he
  push_cast
  linear_combination -h

theorem mob_injective {b : ℝ} (hb : |b| < 1) {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : ‖w‖ < 1) (he : mob b z = mob b w) : z = w := by
  have h := crossing hb hb hz hw he
  rw [sub_self,Complex.ofReal_zero,zero_mul,add_zero,zero_add] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (left_ne hb hb)) h.symm

private theorem norm_sum (A B : ℝ) (w : ℂ) :
    ‖(A:ℂ) + (B:ℂ)*w‖^2 = A^2 + B^2*‖w‖^2 + 2*A*B*w.re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem equal_re {b d : ℝ} (hb : |b| < 1) (hd : |d| < 1) (hne : b ≠ d)
    {w z v y : ℂ} (hw : ‖w‖ = ‖v‖) (hz : ‖z‖ = ‖y‖)
    (hv : ‖v‖ < 1) (hy : ‖y‖ < 1) (he : mob b w = mob d z) (hf : mob b v = mob d y) :
    w.re = v.re := by
  have h₁ := congrArg (fun u : ℂ => ‖u‖^2) (crossing hb hd (hw.trans_lt hv) (hz.trans_lt hy) he)
  have h₂ := congrArg (fun u : ℂ => ‖u‖^2) (crossing hb hd hv hy hf)
  simp only [norm_mul,mul_pow,norm_sum,hw,hz] at h₁ h₂
  have h₃ : 2*(1-b*d)*(d-b)*(1-‖y‖^2)*(w.re-v.re) = 0 := by
    linear_combination h₂ - h₁
  have h₄ : 1-‖y‖^2 ≠ 0 := (sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) hy (show 2 ≠ (0:ℕ) by decide))).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (left_ne hb hd))
      (sub_ne_zero.mpr hne.symm)) h₄))

private theorem conjugate {w v : ℂ} (hw : ‖w‖ = ‖v‖) (hr : w.re = v.re) (hne : w ≠ v) :
    w = conj v := by
  have h := congrArg (fun a : ℝ => a^2) hw
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hr] at h
  have hi : w.im^2 = v.im^2 := by nlinarith
  exact Complex.ext hr ((sq_eq_sq_iff_eq_or_eq_neg.mp hi).resolve_left
    (fun he => hne (Complex.ext hr he)))

theorem circle {b d : ℝ} {w z : Fin 3 → ℂ} {r : ℂ} (hb : |b| < 1) (hd : |d| < 1)
    (hw : ∀ j, ‖w j‖ = ‖w 0‖) (hz : ∀ j, ‖z j‖ = ‖z 0‖) (hw1 : ‖w 0‖ < 1)
    (hz1 : ‖z 0‖ < 1) (hw0 : w 0 ≠ 0) (hr : ‖r‖ = 1) (hr2 : r^2 ≠ 1)
    (h1 : w 1 = w 0 * r) (h2 : w 2 = w 0 * r^2)
    (he : ∀ j, mob b (w j) = mob d (z j)) : b = d := by
  by_contra hne
  have hh (j) := equal_re hb hd hne (hw j) (hz j) hw1 hz1 (he j) (he 0)
  have hr₁ : r ≠ 1 := fun h => hr2 (by rw [h,one_pow])
  have h₁ : w 1 ≠ w 0 := by rw [h1]; exact fun h => hr₁ (mul_left_cancel₀ hw0
    (h.trans (mul_one _).symm))
  have h₂ : w 2 ≠ w 0 := by rw [h2]; exact fun h => hr2 (mul_left_cancel₀ hw0
    (h.trans (mul_one _).symm))
  have eq := (conjugate (hw 1) (hh 1) h₁).trans (conjugate (hw 2) (hh 2) h₂).symm
  rw [h1,h2,sq] at eq
  have hr₀ : r ≠ 0 := norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)
  exact hr₁ (mul_left_cancel₀ hr₀ ((mul_left_cancel₀ hw0 eq).symm.trans (mul_one _).symm))

#print axioms abs_tanh
#print axioms tanh_injective
#print axioms mob_den
#print axioms mob_injective
#print axioms profile_continuous
#print axioms circle

end ADM.Quantum.Osgood.Pair.Survey
