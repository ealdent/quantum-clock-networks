import Logarithm

/- The same correction for the amplitude of the wave itself. No logarithm appears, and the correction
   stops for every start. The two calculations differ in one place only, the
   energy that is squared. -/
namespace Calm
open Filter Topology Complex Set Reach Logarithm

/-- The width of the bell-shaped state in the amplitude h, and the energy that the state feels. Here the
    kinetic energy is η² p²/2 and the potential energy h²/(2η²). -/
noncomputable def still (η : ℝ) : ℂ := -I / (η * (1 - I * η))
noncomputable def energy (η : ℝ) : ℂ := 1 / η ^ 2 - η ^ 2 * still η ^ 2

/-- **The equations for the correction of the amplitude.** The state is exp(-(still + κ W) h²/2 - κ G h⁴/4). -/
structure Direct (G W : ℝ → ℂ) (a : ℝ) : Prop where
  first : ∀ η ∈ Ioo a 0, HasDerivAt G (-I * (4 * η ^ 2 * still η * G η + η ^ 4 / 2 * energy η ^ 2)) η
  second : ∀ η ∈ Ioo a 0, HasDerivAt W (-I * (2 * η ^ 2 * still η * W η - 3 * η ^ 2 * G η + 3 / 2 * η ^ 4 * (η ^ 2 * still η) * energy η)) η

variable {G W : ℝ → ℂ} {a : ℝ}

/-- The two variables describe the same state before the correction. -/
theorem same_width {η : ℝ} (h : η ≠ 0) : width η = η ^ 2 * still η + I / η := by
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 := ne η
  rw [width_is h]; unfold still; field_simp; ring

theorem energy_is {η : ℝ} (h : η ≠ 0) : energy η = (1 - 2 * I * η) / (η ^ 2 * (1 - I * η) ^ 2) := by
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 := ne η
  unfold energy still
  generalize hp : (1 - I * η : ℂ) = p at h1 ⊢
  field_simp
  subst hp
  ring_nf

/-- **What differs.** The usual calculation squares an energy that is larger by the factor 1/η²
    and has the opposite sign. -/
theorem differs {η : ℝ} (h : η ≠ 0) : -(width η ^ 2 - spring η) = -(1 / η ^ 2) * (η ^ 2 * energy η) := by
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  rw [Logarithm.energy_is h, energy_is h]; field_simp

theorem still_re {η : ℝ} (h : η ≠ 0) : (still η).re = 1 / (1 + η ^ 2) := by
  have e := congrArg re (same_width h)
  have h1 : I / (η : ℂ) = ((1 / η : ℝ) : ℂ) * I := by push_cast; ring
  rw [width_re, h1, add_re, re_ofReal_mul, I_re, mul_zero, add_zero, ← ofReal_pow, re_ofReal_mul] at e
  have : η ^ 2 ≠ 0 := by positivity
  field_simp at e ⊢; linarith

/-- **In the amplitude the correction stops**, whatever it is at the start. -/
theorem stops (e : Direct G W a) (a0 : a < 0) (a1 : -1 ≤ a) : ∃ L : ℝ, Tendsto (correction still G W) (𝓝[<] 0) (𝓝 L) := by
  have n1 : ∀ η ∈ Ioo a 0, ‖(η : ℂ)‖ ≤ 1 := fun η h => by rw [norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2]
  obtain ⟨L, hL⟩ := damped (y := G) (s := fun η => (-(I / 2) + -2 * η + 2 * I * η ^ 2 + 0 * η ^ 3) / (1 - I * η) ^ 4) (M := 1 / 2 + 2 + 2 + 0) 4 a0
    (fun η h => (e.first η h).congr_deriv (by
      have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h.2.ne
      have h1 := ne η
      rw [energy_is h.2.ne]; unfold still
      beta_reduce
      generalize G η = g
      generalize hp : (1 - I * η : ℂ) = p at h1 ⊢
      push_cast
      field_simp
      ring_nf
      simp only [I_sq, I_pow_three]
      ring))
    (fun η h => (over η 4 _).trans ((poly ⟨a1.trans_lt h.1, h.2⟩ _ _ _ _).trans (le_of_eq (by simp))))
  obtain ⟨b, ab, b0, small⟩ := near a0 hL
  obtain ⟨L', hL'⟩ := damped (y := W) (s := fun η => 3 * I * η ^ 2 * G η + (0 + 0 * η + 0 * η ^ 2 + -(3 / 2) * (1 - 2 * I * η) * η ^ 3) / (1 - I * η) ^ 3) (M := 3 * (‖L‖ + 1) + 9 / 2) 2 b0
    (fun η h => (e.second η ⟨ab.trans_lt h.1, h.2⟩).congr_deriv (by
      have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h.2.ne
      have h1 := ne η
      rw [energy_is h.2.ne]; unfold still
      beta_reduce
      generalize G η = g
      generalize W η = v
      generalize hp : (1 - I * η : ℂ) = p at h1 ⊢
      push_cast
      field_simp
      ring_nf
      simp only [I_sq, I_pow_three]
      ring))
    (fun η h => by
      have m := n1 η ⟨ab.trans_lt h.1, h.2⟩
      have m2 : ‖(η : ℂ) ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) m
      have m3 : ‖(1 - 2 * I * η : ℂ)‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul, norm_I]; norm_num at m ⊢; linarith)
      refine (norm_add_le _ _).trans (add_le_add ?_ ((over η 3 _).trans ((poly ⟨(a1.trans ab).trans_lt h.1, h.2⟩ _ _ _ _).trans ?_)))
      · rw [norm_mul, norm_mul, norm_mul, norm_I]
        have := mul_le_mul m2 (small η h) (norm_nonneg _) zero_le_one
        norm_num at this ⊢; linarith
      · rw [norm_mul]; norm_num at m3 ⊢; linarith)
  have id0 : Tendsto (fun η : ℝ => η) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have q := (id0.pow 2).const_add 1
  have lim := (q.mul ((continuous_re.tendsto L').comp hL')).neg.sub (((q.pow 2).mul ((continuous_re.tendsto L).comp hL)).const_mul (3 / 2))
  refine ⟨_, lim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with η h
  have p : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [correction, still_re (ne_of_lt h), Function.comp]
  field_simp

/-- **The usual variable gives the same**, if the energy that is squared is the one of the
    amplitude. Then its two equations are those of the amplitude in other letters, and so is the correction. -/
theorem same (e : Direct G W a) {η : ℝ} (h : η ∈ Ioo a 0) :
    HasDerivAt (fun η : ℝ => (η : ℂ) ^ 4 * G η) (-I * (4 * width η * (η ^ 4 * G η) + η ^ 4 / 2 * (η ^ 2 * energy η) ^ 2)) η ∧
    HasDerivAt (fun η : ℝ => (η : ℂ) ^ 2 * W η) (-I * (2 * width η * (η ^ 2 * W η) - 3 * (η ^ 4 * G η) + 3 / 2 * η ^ 4 * (width η - I / η) * (η ^ 2 * energy η))) η ∧
    correction width (fun η => (η : ℂ) ^ 4 * G η) (fun η => (η : ℂ) ^ 2 * W η) η = correction still G W η := by
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h.2.ne
  have h0' : η ≠ 0 := h.2.ne
  have i : HasDerivAt (fun η : ℝ => (η : ℂ)) 1 η := ofRealCLM.hasDerivAt
  refine ⟨((i.pow 4).mul (e.first η h)).congr_deriv ?_, ((i.pow 2).mul (e.second η h)).congr_deriv ?_, ?_⟩
  · rw [same_width h0']; simp only [Pi.pow_apply]; push_cast; field_simp; ring_nf; simp only [I_sq]; ring
  · rw [same_width h0']; simp only [Pi.pow_apply]; push_cast; field_simp; ring_nf; simp only [I_sq]; ring
  · have p : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [correction, width_re, still_re h0', ← ofReal_pow, re_ofReal_mul]
    field_simp

/-- The solution that does not swing in the far past, written out. -/
noncomputable def G₀ (η : ℝ) : ℂ := (-(5 / 16) + 3 / 4 * (I * η) - 1 / 2 * (I * η) ^ 2) / (1 - I * η) ^ 4
noncomputable def W₀ (η : ℝ) : ℂ := (39 / 32 - 117 / 32 * (I * η) + 39 / 8 * (I * η) ^ 2 - 15 / 4 * (I * η) ^ 3 + 3 / 2 * (I * η) ^ 4) / (1 - I * η) ^ 3

theorem explicit (a : ℝ) : Direct G₀ W₀ a := by
  have z (η : ℝ) : HasDerivAt (fun η : ℝ => I * (η : ℂ)) I η := by simpa using (ofRealCLM.hasDerivAt (x := η)).const_mul I
  constructor <;> intro η h
  all_goals
    have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h.2.ne
    have h1 := ne η
    have hz := z η
  · have d := (((hz.const_mul (3 / 4)).const_add (-(5 / 16))).fun_sub ((hz.fun_pow 2).const_mul (1 / 2))).fun_div ((hz.const_sub 1).fun_pow 4) (pow_ne_zero 4 h1)
    refine (d.congr_of_eventuallyEq (Eventually.of_forall fun x => by unfold G₀; ring)).congr_deriv ?_
    rw [energy_is h.2.ne]; unfold still G₀
    generalize hp : (1 - I * η : ℂ) = p at h1 ⊢
    push_cast
    field_simp
    subst hp
    ring
  · have d := ((((((hz.const_mul (117 / 32)).const_sub (39 / 32)).fun_add ((hz.fun_pow 2).const_mul (39 / 8))).fun_sub ((hz.fun_pow 3).const_mul (15 / 4))).fun_add ((hz.fun_pow 4).const_mul (3 / 2)))).fun_div ((hz.const_sub 1).fun_pow 3) (pow_ne_zero 3 h1)
    refine (d.congr_of_eventuallyEq (Eventually.of_forall fun x => by unfold W₀; ring)).congr_deriv ?_
    rw [energy_is h.2.ne]; unfold still G₀ W₀
    generalize hp : (1 - I * η : ℂ) = p at h1 ⊢
    push_cast
    field_simp
    subst hp
    obtain ⟨i2, i3, i4, i5, -⟩ := powers
    ring_nf
    simp only [i2, i3, i4, i5]
    ring

/-- **In this solution the correction is the same at all times.** It is -3/4, in units of κ H²/k³. -/
theorem steady {η : ℝ} (h : η ≠ 0) : correction still G₀ W₀ η = -(3 / 4) := by
  have h1 := ne η
  have h2 : (1 + I * η : ℂ) ≠ 0 := by have := ne (-η); push_cast at this; simpa using this
  have p : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
  have p' : (1 + η ^ 2 : ℂ) = (1 - I * η) * (1 + I * η) := by linear_combination ((η : ℂ) ^ 2) * I_sq
  obtain ⟨i2, i3, i4, i5, i6⟩ := powers
  have i7 : I ^ 7 = -I := by rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add, i4, i3, one_mul]
  have g : (G₀ η).re = (-(5 / 16) - 5 / 8 * η ^ 2 - 5 / 16 * η ^ 4 + 1 / 2 * η ^ 6) / (1 + η ^ 2) ^ 4 := by
    have e : G₀ η = (((-(5 / 16) - 5 / 8 * η ^ 2 - 5 / 16 * η ^ 4 + 1 / 2 * η ^ 6) / (1 + η ^ 2) ^ 4 : ℝ) : ℂ)
        + (((-(1 / 2) * η - 5 / 4 * η ^ 3 - 5 / 4 * η ^ 5) / (1 + η ^ 2) ^ 4 : ℝ) : ℂ) * I := by
      have key : (-(5 / 16) + 3 / 4 * (I * η) - 1 / 2 * (I * η) ^ 2 : ℂ) * (1 + I * η) ^ 4 = -(5 / 16) - 5 / 8 * η ^ 2 - 5 / 16 * η ^ 4 + 1 / 2 * η ^ 6 + (-(1 / 2) * η - 5 / 4 * η ^ 3 - 5 / 4 * η ^ 5) * I := by
        ring_nf
        simp only [i2, i3, i4, i5, i6]
        ring
      unfold G₀; push_cast
      rw [div_mul_eq_mul_div _ _ I, ← add_div, p', ← key, mul_pow (1 - I * η : ℂ), mul_div_mul_right _ _ (pow_ne_zero 4 h2)]
    rw [e, add_re, re_ofReal_mul, I_re, ofReal_re, mul_zero, add_zero]
  have w : (W₀ η).re = (39 / 32 + 39 / 16 * η ^ 2 + 39 / 32 * η ^ 4 - 3 / 4 * η ^ 6) / (1 + η ^ 2) ^ 3 := by
    have e : W₀ η = (((39 / 32 + 39 / 16 * η ^ 2 + 39 / 32 * η ^ 4 - 3 / 4 * η ^ 6) / (1 + η ^ 2) ^ 3 : ℝ) : ℂ)
        + (((-(9 / 8) * η ^ 3 - 15 / 8 * η ^ 5 - 3 / 2 * η ^ 7) / (1 + η ^ 2) ^ 3 : ℝ) : ℂ) * I := by
      have key : (39 / 32 - 117 / 32 * (I * η) + 39 / 8 * (I * η) ^ 2 - 15 / 4 * (I * η) ^ 3 + 3 / 2 * (I * η) ^ 4 : ℂ) * (1 + I * η) ^ 3 = 39 / 32 + 39 / 16 * η ^ 2 + 39 / 32 * η ^ 4 - 3 / 4 * η ^ 6 + (-(9 / 8) * η ^ 3 - 15 / 8 * η ^ 5 - 3 / 2 * η ^ 7) * I := by
        ring_nf
        simp only [i2, i3, i4, i5, i6, i7]
        ring
      unfold W₀; push_cast
      rw [div_mul_eq_mul_div _ _ I, ← add_div, p', ← key, mul_pow (1 - I * η : ℂ), mul_div_mul_right _ _ (pow_ne_zero 3 h2)]
    rw [e, add_re, re_ofReal_mul, I_re, ofReal_re, mul_zero, add_zero]
  rw [correction, g, w, still_re h]
  field_simp; ring

#print axioms explicit
#print axioms steady
#print axioms same_width
#print axioms differs
#print axioms stops
#print axioms same
end Calm
