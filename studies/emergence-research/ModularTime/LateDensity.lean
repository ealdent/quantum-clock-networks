import ModularTime.LateHarmonic

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def ripple (b : SeqR) (x : ℝ) := 2*wave b freq x
def density (b : SeqR) (x : ℝ) := 1 + ripple b x
def V (b : SeqR) (t : ℝ) := mean fun x => density b x * tone t x
def correction (b : SeqR) (t : ℝ) := mean fun x => ripple b x * tone t x

variable {b c : SeqR} {r : ℝ}

theorem ripple_cont (h : Summable b) : Continuous (ripple b) :=
  continuous_const.mul (wave_cont h _)
theorem density_cont (h : Summable b) : Continuous (density b) :=
  continuous_const.add (ripple_cont h)

theorem ripple_le (h : Ball b r) (x : ℝ) : |ripple b x| ≤ 4*r := by
  rw [ripple,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [wave_bound h freq x,h.pos]

theorem density_pos (h : Ball b (1/32)) (x : ℝ) : 0 < density b x := by
  unfold density
  linarith [(abs_le.mp (ripple_le h x)).1]

theorem ripple_mean (h : Summable b) : mean (ripple b) = 0 := by
  have z := (wave_swap h freq (continuous_const (y := (1:ℝ)))
    (fun _ _ => by simp)).tsum_eq
  simp only [mul_one,no_tone,mul_zero,tsum_zero] at z
  unfold ripple
  rw [mean_mul,← z,mul_zero]

theorem density_mean (h : Summable b) : mean (density b) = 1 := by
  unfold density
  rw [mean_add continuous_const (ripple_cont h),ripple_mean h,mean_const,add_zero]

theorem V_mono (h : Ball b (1/32)) (t : ℝ) (t0 : 0 ≤ t) (tp : t ≤ π) :
    cos t ≤ V b t := by
  have e := mean_le (f := fun x => cos t * density b x)
    (g := fun x => density b x * tone t x)
    (continuous_const.mul (density_cont h.sum)) ((density_cont h.sum).mul (tone_cont _))
    (fun x hx => by
      dsimp only
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.cos_le_cos_of_nonneg_of_le_pi
          (mul_nonneg (by linarith [hx.1]) t0) tp
          (mul_le_of_le_one_left t0 hx.2)) (density_pos h _).le)
  rwa [mean_mul,density_mean h.sum,mul_one] at e

theorem V_upper (h : Ball b (1/32)) (t : ℝ) : V b t ≤ 1 := by
  exact (mean_le ((density_cont h.sum).mul (tone_cont t)) (density_cont h.sum) fun x _ =>
    mul_le_of_le_one_right (density_pos h x).le (cos_le_one _)).trans
    (density_mean h.sum).le

theorem V_step (h : Ball b (1/32)) {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (tp : t ≤ π) :
    V b t ≤ V b s := by
  apply mean_le ((density_cont h.sum).mul (tone_cont _)) ((density_cont h.sum).mul (tone_cont _))
  intro x hx
  have p : 0 ≤ x := by linarith [hx.1]
  exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg p s0) ((mul_le_of_le_one_left (s0.trans st) hx.2).trans tp)
    (mul_le_mul_of_nonneg_left st p)) (density_pos h x).le

theorem correction_swap {f : ℝ → ℝ} (h : Summable b) (hf : Continuous f)
    (ok : ∀ x ∈ Icc (1/2:ℝ) 1, |f x| ≤ 1) :
    HasSum (fun j => b j * (2 * mean (fun x => tone (freq j) x * f x)))
      (mean (fun x => ripple b x * f x)) := by
  have e := (wave_swap h freq hf ok).mul_left (2:ℝ)
  simp only [ripple,mul_assoc,mean_mul]
  convert e using 2
  ring

theorem correction_freq (h : Summable b) (j : ℕ) : correction b (freq j) = b j := by
  have f := (correction_swap h (tone_cont (freq j)) (fun _ _ => tone_abs _ _)).tsum_eq
  simp_rw [orth] at f
  rw [tsum_eq_single j (fun i hij => by rw [if_neg hij,mul_zero]),if_pos rfl,mul_one] at f
  exact f.symm

theorem V_split (h : Summable b) (t : ℝ) :
    V b t = mean (tone t) + correction b t := by
  simp only [V,density,add_mul,one_mul,correction]
  exact mean_add (tone_cont _) ((ripple_cont h).mul (tone_cont _))

theorem V_freq (h : Summable b) (j : ℕ) : V b (freq j) = b j := by
  rw [V_split h,no_tone,zero_add,correction_freq h]

theorem V_sub (h : Summable b) (g : Summable c) (t : ℝ) :
    V b t - V c t = correction (b-c) t := by
  rw [V_split h,V_split g,add_sub_add_left_eq_sub,correction,correction,
    ← mean_sub ((ripple_cont h).mul (tone_cont _)) ((ripple_cont g).mul (tone_cont _))]
  unfold correction
  congr 1
  funext x
  simp only [ripple,wave_sub h g,mul_sub,sub_mul]

end ModularTime.Alarm

