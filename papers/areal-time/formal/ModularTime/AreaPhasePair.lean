import ModularTime.AreaPhaseRisk

/-! The two-ray phase law attains the bound with both quadratures
at equal mean price and with exactly the requested transported overlap. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader
open MeasureTheory Set Real
set_option maxHeartbeats 1050000

def pairLaw : Measure Bool :=
  ENNReal.ofReal (1/2) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure pairLaw where
  measure_univ := by
    rw [pairLaw,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply_of_mem
      (mem_univ true),Measure.dirac_apply_of_mem (mem_univ false),smul_eq_mul]
    rw [show (1:ENNReal) + 1 = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),show (1:ℝ)/2*2=1 by norm_num]
    exact ENNReal.ofReal_one

theorem pair_mean (f : Bool → ℂ) :
    (∫ t, f t ∂pairLaw) = (f true + f false)/2 := by
  rw [pairLaw,integral_smul_measure,integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal (by norm_num),Complex.real_smul]
  push_cast
  ring

def signed (v : ℝ) (t : Bool) : ℝ := if t then v else -v

theorem pair_cosine (v : ℝ) :
    (∫ t, rotate (signed v t) ∂pairLaw) = (cos v : ℂ) := by
  rw [pair_mean]
  have h (u : ℝ) : (rotate u).im = sin (-u) := Complex.exp_ofReal_mul_I_im _
  simp only [signed,if_true,Bool.false_eq_true,if_false]
  rw [div_eq_iff (by norm_num : (2:ℂ) ≠ 0)]
  apply Complex.ext
  · simp only [Complex.add_re,rotate_re,cos_neg,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat]
    ring
  · simp only [Complex.add_im,h,neg_neg,sin_neg,Complex.mul_im,Complex.ofReal_im,
      Complex.im_ofNat]
    ring

theorem signed_add (a b : ℝ) (t : Bool) :
    rotate (signed a t) * rotate (signed b t) = rotate (signed (a+b) t) := by
  rw [rotate,rotate,rotate,← Complex.exp_add]
  congr 1
  cases t <;> simp [signed] <;> ring

def rays (a b : ℝ) (ha : 0 ≤ a) : Fiber Bool where
  μ := pairLaw
  probability := inferInstance
  X := 2*a
  Y _ := 2*a
  f := signed a
  g t := rotate (signed b t)
  nonneg := by positivity
  pos _ := by positivity
  cost := Integrable.of_finite
  phase := measurable_of_finite _
  density := measurable_of_finite _
  bound _ := (rotate_norm _).le
  geometry t := by cases t <;> simp [signed] <;> nlinarith

theorem rays_values {a b : ℝ} (ha : 0 ≤ a) :
    (rays a b ha).before = |cos b| ∧ (rays a b ha).after = |cos (a+b)| ∧
    (rays a b ha).energy = 4*a := by
  unfold Fiber.before Fiber.after Fiber.energy
  have hc : (∫ _t : Bool, 2*a ∂pairLaw) = 2*a := by
    rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  simp only [rays,signed_add,pair_cosine,Complex.norm_real,norm_eq_abs,hc,true_and]
  ring

theorem attain {r e : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (he : 0 ≤ e) :
    ∃ P : Fiber Bool, P.before = r ∧ P.energy ≤ e ∧
      binaryError P.after = priceCurve r e ∧
      P.after = sin (max 0 (arcsin r - e/4)) := by
  let a := min (e/4) (arcsin r)
  let b := π/2-arcsin r
  have h0 := arcsin_nonneg.mpr hr.1
  have ha : 0 ≤ a := le_min (by positivity) h0
  have hd : 0 ≤ arcsin r - a := sub_nonneg.mpr (min_le_right _ _)
  have hu : arcsin r - a ≤ π/2 := by linarith [arcsin_le_pi_div_two r]
  have hb : cos b = r := by
    rw [show b = π/2-arcsin r from rfl,cos_pi_div_two_sub,sin_arcsin (by linarith [hr.1]) hr.2]
  have hc : cos (a+b) = sin (arcsin r-a) := by
    rw [show a+b = π/2-(arcsin r-a) by unfold b; ring,cos_pi_div_two_sub]
  have hm : max 0 (arcsin r-e/4) = arcsin r-a := by
    unfold a
    rcases le_total (e/4) (arcsin r) with h | h
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h),sub_self]
  obtain ⟨h1,h2,h3⟩ := rays_values (b:=b) ha
  rw [hb,abs_of_nonneg hr.1] at h1
  rw [hc,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hd
    (hu.trans (by linarith [pi_pos])))] at h2
  refine ⟨rays a b ha,h1,?_,?_,by rw [hm,h2]⟩
  · rw [h3]
    linarith only [show a ≤ e/4 from min_le_left _ _]
  rw [binaryError,h2,arcsin_sin (by linarith [pi_pos]) hu,priceCurve,hm]

theorem perfect_iff {r e : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (∃ P : Fiber Bool, P.before = r ∧ P.energy ≤ e ∧ P.after = 0) ↔
    4 * arcsin r ≤ e := by
  constructor
  · rintro ⟨P,rfl,h,hp⟩
    exact (P.perfect_cost hp).trans h
  intro h
  have he : 0 ≤ e := (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (arcsin_nonneg.mpr hr.1)).trans h
  obtain ⟨P,hb,hc,_,ha⟩ := attain hr he
  rw [max_eq_left (show arcsin r-e/4 ≤ 0 by linarith),sin_zero] at ha
  exact ⟨P,hb,hc,ha⟩

theorem binary_minimum {r e : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (he : 0 ≤ e) :
    IsLeast {p | ∃ P : Fiber Bool, r ≤ P.before ∧ P.energy ≤ e ∧ p = binaryError P.after}
      (priceCurve r e) := by
  obtain ⟨P,hb,hc,ha,_⟩ := attain hr he
  refine ⟨⟨P,hb.ge,hc,ha.symm⟩,?_⟩
  rintro p ⟨T,h0,h1,rfl⟩
  have hl := max_le (arcsin_nonneg.mpr T.after_mem.1)
    (show arcsin r-e/4 ≤ arcsin T.after by
      linarith only [arcsin_le_arcsin h0,T.angular_cost,h1])
  have hu : arcsin T.after ≤ π := (arcsin_le_pi_div_two _).trans (by linarith [pi_pos])
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (antitoneOn_cos ⟨le_max_left _ _,hl.trans hu⟩
      ⟨arcsin_nonneg.mpr T.after_mem.1,hu⟩ hl) _) (by norm_num)

end ModularTime.Gowdy.HistoryReader
