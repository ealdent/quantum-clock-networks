import ModularTime.AreaMeter

/-! A strict ordering of the logarithmic slopes in Nicholson's integral.
All integrals here are Lebesgue integrals over the positive half-line. -/
noncomputable section
namespace ModularTime.Gowdy.Nicholson
open Real Set MeasureTheory
set_option maxHeartbeats 800000

abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
abbrev mass (f : ℝ → ℝ) := ∫ y, f y ∂μ
def score (y : ℝ) := y^2/(2*(1+y^2))

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem positive (hi : Integrable f μ) (h : ∀ y : ℝ, 0 < y → 0 ≤ f y)
    (ha : 0 ≤ a) (hab : a < b) (hn : ∀ y ∈ Ioo a b, 0 < f y) :
    0 < mass f := by
  have hnn : 0 ≤ᶠ[ae μ] f := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    exact h y hy
  apply (integral_pos_iff_support_of_nonneg_ae hnn hi).mpr
  have hs : Ioo a b ⊆ Ioi (0:ℝ) := fun _ hy => ha.trans_lt hy.1
  have hp : 0 < μ (Ioo a b) := by
    rw [μ,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hs,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hp.trans_le (measure_mono (fun y hy => (hn y hy).ne'))

theorem pos_mass (hi : Integrable f μ) (h : ∀ y : ℝ, 0 < y → 0 < f y) :
    0 < mass f :=
  positive hi (fun y hy => (h y hy).le) le_rfl zero_lt_one (fun y hy => h y hy.1)

theorem score_lt (ha : 0 < a) (hab : a < b) : score a < score b := by
  unfold score
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_pos (sub_pos.mpr hab) (by linarith : 0 < b+a)]

def mean (f : ℝ → ℝ) := mass (fun y => score y * f y) / mass f

theorem pivot (hi : Integrable f μ) (hp : ∀ y : ℝ, 0 < y → 0 < f y)
    (hj : Integrable (fun y => score y * f y) μ) :
    ∃ y : ℝ, 0 < y ∧ score y = mean f := by
  have h := pos_mass hi hp
  have h₀ : 0 < mean f := div_pos (pos_mass hj (fun y hy =>
    mul_pos (by unfold score;positivity) (hp y hy))) h
  have h₁ : mean f < 1/2 := by
    have he := pos_mass ((hi.const_mul (1/2:ℝ)).sub hj) (fun y hy => by
      have hu : score y < 1/2 := by
        unfold score;rw [div_lt_iff₀ (by positivity)];linarith
      exact sub_pos.mpr (mul_lt_mul_of_pos_right hu (hp y hy)))
    unfold mean
    apply (div_lt_iff₀ h).mpr
    unfold mass at *
    simp only [Pi.sub_apply] at he
    rw [integral_sub (hi.const_mul _) hj,integral_const_mul] at he
    exact sub_pos.mp he
  have h₂ : 0 < 1-2*mean f := by linarith
  let y := √(2*mean f/(1-2*mean f))
  refine ⟨y,by unfold y;positivity,?_⟩
  have he : y^2 = 2*mean f/(1-2*mean f) := Real.sq_sqrt (by positivity)
  unfold score
  rw [div_eq_iff (by positivity)]
  linarith only [(eq_div_iff h₂.ne').mp he]

theorem ordered (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : Integrable (fun y => score y * f y) μ)
    (hg' : Integrable (fun y => score y * g y) μ)
    (hp : ∀ y : ℝ, 0 < y → 0 < f y) (hq : ∀ y : ℝ, 0 < y → 0 < g y)
    (hr : StrictMonoOn (fun y => g y/f y) (Ioi 0)) :
    mean f < mean g := by
  obtain ⟨x,hx,he⟩ := pivot hf hp hf'
  let c := g x / f x
  let D := fun y => (score y * g y - mean f * g y) -
      c*(score y * f y - mean f * f y)
  have hi : Integrable D μ :=
    (hg'.sub (hg.const_mul _)).sub ((hf'.sub (hf.const_mul _)).const_mul _)
  have hd (y : ℝ) (hy : 0 < y) (hn : y ≠ x) : 0 < D y := by
    have e : D y = (score y-score x)*(g y-c*f y) := by
      unfold D;rw [he];ring
    rw [e]
    rcases hn.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (score_lt hy h))
        (sub_neg.mpr ((div_lt_iff₀ (hp y hy)).mp (hr hy hx h)))
    · exact mul_pos (sub_pos.mpr (score_lt hx h))
        (sub_pos.mpr ((lt_div_iff₀ (hp y hy)).mp (hr hx hy h)))
  have hnn (y : ℝ) (hy : 0 < y) : 0 ≤ D y := by
    by_cases hn : y = x
    · subst y; unfold D;rw [he];simp
    · exact (hd y hy hn).le
  have hpos := positive hi hnn hx.le (by linarith : x < x+1)
    (fun y hy => hd y (hx.trans hy.1) hy.1.ne')
  have eq : mass (fun y => score y * f y) - mean f * mass f = 0 := by
    unfold mean;rw [div_mul_cancel₀ _ (pos_mass hf hp).ne',sub_self]
  have e : mass D =
      mass (fun y => score y * g y) - mean f * mass g -
      c * (mass (fun y => score y * f y) - mean f * mass f) := by
    unfold mass D
    have gg : Integrable (fun y => score y*g y - mean f*g y) μ := hg'.sub (hg.const_mul _)
    have ff : Integrable (fun y => score y*f y - mean f*f y) μ := hf'.sub (hf.const_mul _)
    rw [integral_sub gg (ff.const_mul c),
      integral_const_mul,integral_sub hg' (hg.const_mul _),integral_sub hf' (hf.const_mul _),
      integral_const_mul,integral_const_mul]
  rw [e,eq,mul_zero,sub_zero] at hpos
  exact (lt_div_iff₀ (pos_mass hg hq)).mpr (sub_pos.mp hpos)

end ModularTime.Gowdy.Nicholson
