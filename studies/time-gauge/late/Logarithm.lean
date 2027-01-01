import Reach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- The first correction to the strength of the waves that inflation leaves behind, as it is computed in
   the literature. The variable there is the amplitude of the wave times the size of the universe. In every
   solution the correction grows without end as η goes to zero. The units are those of
   one wave number and one Hubble length. -/
namespace Logarithm
open Filter Topology Complex Set Reach

/-- The width of the bell-shaped state of a wave in this variable, and the strength of the spring that
    holds the wave. -/
noncomputable def width (η : ℝ) : ℂ := (η ^ 2 + I / η) / (1 + η ^ 2)
noncomputable def spring (η : ℝ) : ℂ := 1 - 2 / η ^ 2

/-- **The equations for the correction.** The state is exp(-(width + κ Ω) v²/2 - κ Γ v⁴/4). What is squared
    in the correction is the energy that holds in this variable. -/
structure Usual (Γ Ω : ℝ → ℂ) (a : ℝ) : Prop where
  first : ∀ η ∈ Ioo a 0, HasDerivAt Γ (-I * (4 * width η * Γ η + η ^ 4 / 2 * (width η ^ 2 - spring η) ^ 2)) η
  second : ∀ η ∈ Ioo a 0, HasDerivAt Ω (-I * (2 * width η * Ω η - 3 * Γ η - 3 / 2 * η ^ 4 * width η * (width η ^ 2 - spring η))) η

/-- The correction to the mean square of the wave, relative to its uncorrected value. -/
noncomputable def correction (w Γ Ω : ℝ → ℂ) (η : ℝ) : ℝ := -(Ω η).re / (w η).re - 3 * (Γ η).re / (2 * (w η).re ^ 2)

theorem width_is {η : ℝ} (h : η ≠ 0) : width η = I / η - I * η / (1 - I * η) := by
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 := ne η
  have h2 : (1 + η ^ 2 : ℂ) = (1 - I * η) * (1 + I * η) := by linear_combination ((η : ℂ) ^ 2) * I_sq
  have h3 : (1 + I * η : ℂ) ≠ 0 := by
    have := ne (-η); push_cast at this; simpa using this
  unfold width; rw [h2, div_eq_iff (mul_ne_zero h1 h3)]
  have e : (I / η - I * η / (1 - I * η)) * ((1 - I * η) * (1 + I * η)) = I / η * ((1 - I * η) * (1 + I * η)) - I * η * (1 + I * η) := by
    rw [sub_mul]; congr 1; field_simp
  rw [e]; field_simp
  linear_combination ((η : ℂ) ^ 3 + η ^ 2 * I) * I_sq

theorem width_re (η : ℝ) : (width η).re = η ^ 2 / (1 + η ^ 2) := by
  have e : width η = ((η ^ 2 / (1 + η ^ 2) : ℝ) : ℂ) + ((1 / η / (1 + η ^ 2) : ℝ) : ℂ) * I := by
    unfold width; push_cast; ring
  rw [e, add_re, re_ofReal_mul, I_re, ofReal_re]; ring

/-- What is squared. -/
theorem energy_is {η : ℝ} (h : η ≠ 0) : width η ^ 2 - spring η = (1 - 2 * I * η) / (η ^ 2 * (1 - I * η) ^ 2) := by
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 := ne η
  rw [width_is h]; unfold spring; field_simp
  have e4 : I ^ 4 = 1 := I_pow_four
  have e3 : I ^ 3 = -I := I_pow_three
  ring_nf
  simp only [I_sq, e3, e4]
  ring

/-- Powers of i, for calculations. -/
theorem powers : I ^ 2 = -1 ∧ I ^ 3 = -I ∧ I ^ 4 = 1 ∧ I ^ 5 = I ∧ I ^ 6 = -1 := by
  have h := I_sq
  have h4 := I_pow_four
  refine ⟨h, I_pow_three, h4, ?_, ?_⟩
  · linear_combination I * h4
  · linear_combination I ^ 2 * h4 + h

theorem ne_le (η : ℝ) : 1 ≤ ‖(1 - I * η : ℂ)‖ := by
  have := abs_re_le_norm (1 - I * η : ℂ)
  simpa using this

/-- A quotient by powers of 1 - iη is at most as large as what is above it. -/
theorem over (η : ℝ) (n : ℕ) (z : ℂ) : ‖z / (1 - I * η) ^ n‖ ≤ ‖z‖ := by
  rw [norm_div, norm_pow]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (ne_le η))

theorem poly {η : ℝ} (h : η ∈ Ioo (-1 : ℝ) 0) (a b c d : ℂ) : ‖a + b * η + c * η ^ 2 + d * η ^ 3‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have e : ‖(η : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2]
  have m : ∀ (z : ℂ) (n : ℕ), ‖z * (η : ℂ) ^ n‖ ≤ ‖z‖ := fun z n => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) e)
  have m1 := m b 1; rw [pow_one] at m1
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl m1)) (m c 2))) (m d 3))

/-- The logarithm of -η, times η, is bounded. -/
theorem log_le {η : ℝ} (h : η ∈ Ioo (-1 : ℝ) 0) : |η * Real.log (-η)| ≤ 1 := by
  have := (Real.abs_log_mul_self_lt (-η) (by linarith [h.2]) (by linarith [h.1])).le
  rwa [mul_neg, abs_neg, mul_comm] at this

theorem log_rate {η : ℝ} (h : η < 0) : HasDerivAt (fun η : ℝ => ((Real.log (-η) : ℝ) : ℂ)) (1 / η) η := by
  have h1 := ((hasDerivAt_id η).neg.log (by simp only [id, Pi.neg_apply]; linarith)).ofReal_comp
  refine (h1.congr_deriv ?_)
  simp only [id, Pi.neg_apply]; push_cast; rw [neg_div_neg_eq]

theorem inv_rate {η : ℝ} (h : η ≠ 0) : HasDerivAt (fun η : ℝ => (1 / η : ℂ)) (-1 / η ^ 2) η := by
  have h1 := ((hasDerivAt_inv h).ofReal_comp)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv ?_
  push_cast; rw [neg_div, one_div]

/-- Near η = 0 a curve with a limit is bounded. -/
theorem near {y : ℝ → ℂ} {L : ℂ} {a : ℝ} (a0 : a < 0) (l : Tendsto y (𝓝[<] 0) (𝓝 L)) : ∃ b, a ≤ b ∧ b < 0 ∧ ∀ η ∈ Ioo b 0, ‖y η‖ ≤ ‖L‖ + 1 := by
  have e : ∀ᶠ η in 𝓝[<] (0 : ℝ), ‖y η‖ < ‖L‖ + 1 := l.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨b, hb, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp e
  exact ⟨max a b, le_max_left _ _, max_lt a0 hb, fun η h => (hs ⟨(le_max_right _ _).trans_lt h.1, h.2⟩).le⟩

variable {Γ Ω : ℝ → ℂ} {a : ℝ}

/-- **The first coefficient contains a logarithm.** -/
theorem quartic (e : Usual Γ Ω a) (a0 : a < 0) (a1 : -1 ≤ a) :
    ∃ y : ℝ → ℂ, ∃ L, Tendsto y (𝓝[<] 0) (𝓝 L) ∧ ∀ η, η ≠ 0 → Γ η = η ^ 4 * (I / (6 * η ^ 3) + 5 * I / (3 * η) + 8 / 3 * (Real.log (-η) : ℝ) + y η) := by
  set y : ℝ → ℂ := fun η => (1 / η : ℂ) ^ 4 * Γ η - (I / 6 * (1 / η : ℂ) ^ 3 + 5 / 3 * I * (1 / η) + 8 / 3 * (Real.log (-η) : ℝ)) with hy
  set s : ℝ → ℂ := fun η => -(32 / 3) * ((η * Real.log (-η) : ℝ) : ℂ) / (1 - I * η) + (-(7 / 2) * I - 10 * η + 11 * I * η ^ 2 + 4 * η ^ 3) / (1 - I * η) ^ 4 with hs
  have d : ∀ η ∈ Ioo a 0, HasDerivAt y (-((4 : ℕ) * (η / (1 - I * η))) * y η + s η) η := fun η h => by
    have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h.2.ne
    have h1 := ne η
    have i := inv_rate h.2.ne
    refine (((i.pow 4).mul (e.first η h)).sub ((((i.pow 3).const_mul (I / 6)).add (i.const_mul (5 / 3 * I))).add ((log_rate h.2).const_mul (8 / 3)))).congr_deriv ?_
    rw [energy_is h.2.ne, width_is h.2.ne]
    simp only [hy, hs]
    push_cast
    generalize (Real.log (-η) : ℂ) = l
    generalize Γ η = g
    obtain ⟨i2, i3, i4, i5, i6⟩ := powers
    simp only [Pi.pow_apply]
    generalize hp : (1 - I * η : ℂ) = p at h1 ⊢
    field_simp
    subst hp
    ring_nf
    simp only [i2, i3, i4, i5, i6]
    ring
  have b : ∀ η ∈ Ioo a 0, ‖s η‖ ≤ 32 / 3 + (7 / 2 + 10 + 11 + 4) := fun η h => by
    have h' : η ∈ Ioo (-1 : ℝ) 0 := ⟨a1.trans_lt h.1, h.2⟩
    simp only [hs]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have := over η 1 (-(32 / 3) * ((η * Real.log (-η) : ℝ) : ℂ))
      rw [pow_one] at this
      refine this.trans ?_
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc _ ≤ ‖(-(32 / 3) : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left (log_le h') (norm_nonneg _)
        _ = _ := by norm_num
    · refine (over η 4 _).trans ?_
      have := poly h' (-(7 / 2) * I) (-10) (11 * I) 4
      rw [show (-(7 / 2) * I - 10 * η + 11 * I * η ^ 2 + 4 * η ^ 3 : ℂ) = -(7 / 2) * I + -10 * η + 11 * I * η ^ 2 + 4 * η ^ 3 by ring]
      refine this.trans (le_of_eq ?_)
      simp
  obtain ⟨L, hL⟩ := damped 4 a0 d b
  refine ⟨y, L, hL, fun η h => ?_⟩
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  simp only [hy]; field_simp; ring

/-- **The second coefficient contains another one.** -/
theorem square (e : Usual Γ Ω a) (a0 : a < 0) (a1 : -1 ≤ a) :
    ∃ w : ℝ → ℂ, ∃ L, Tendsto w (𝓝[<] 0) (𝓝 L) ∧ ∀ η, η ≠ 0 → Ω η = η ^ 2 * (-2 * (Real.log (-η) : ℝ) + w η) := by
  obtain ⟨y, L, hL, hy⟩ := quartic e a0 a1
  obtain ⟨b, ab, b0, small⟩ := near a0 hL
  set w : ℝ → ℂ := fun η => (1 / η : ℂ) ^ 2 * Ω η + 2 * (Real.log (-η) : ℝ) with hw
  set s : ℝ → ℂ := fun η => 4 * ((η * Real.log (-η) : ℝ) : ℂ) / (1 - I * η) + 8 * I * η * ((η * Real.log (-η) : ℝ) : ℂ) + 3 * I * η ^ 2 * y η
    + -(3 / 2) * I * η ^ 2 / (1 - I * η) ^ 3 + -5 * η with hs
  have d : ∀ η ∈ Ioo b 0, HasDerivAt w (-((2 : ℕ) * (η / (1 - I * η))) * w η + s η) η := fun η h => by
    have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h.2.ne
    have h1 := ne η
    have i := inv_rate h.2.ne
    refine (((i.pow 2).mul (e.second η ⟨ab.trans_lt h.1, h.2⟩)).add ((log_rate h.2).const_mul 2)).congr_deriv ?_
    rw [energy_is h.2.ne, width_is h.2.ne, hy η h.2.ne]
    simp only [hw, hs]
    push_cast
    generalize (Real.log (-η) : ℂ) = l
    generalize Ω η = g
    generalize y η = y
    obtain ⟨i2, i3, i4, i5, _⟩ := powers
    simp only [Pi.pow_apply]
    generalize hp : (1 - I * η : ℂ) = p at h1 ⊢
    field_simp
    subst hp
    ring_nf
    simp only [i2, i3, i4, i5]
    ring
  have bd : ∀ η ∈ Ioo b 0, ‖s η‖ ≤ 4 + 8 + 3 * (‖L‖ + 1) + 3 / 2 + 5 := fun η h => by
    have h' : η ∈ Ioo (-1 : ℝ) 0 := ⟨(a1.trans ab).trans_lt h.1, h.2⟩
    have n1 : ‖(η : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [h'.1, h'.2]
    have n2 : ‖(η : ℂ) ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) n1
    have l1 : ‖((η * Real.log (-η) : ℝ) : ℂ)‖ ≤ 1 := by rw [norm_real]; exact log_le h'
    have ny := small η h
    simp only [hs]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
    · have := over η 1 (4 * ((η * Real.log (-η) : ℝ) : ℂ))
      rw [pow_one] at this
      refine this.trans ?_
      rw [norm_mul]; norm_num at l1 ⊢; linarith
    · rw [norm_mul, norm_mul, norm_mul, norm_I]
      have := mul_le_one₀ n1 (norm_nonneg _) l1
      norm_num at this ⊢; linarith
    · rw [norm_mul, norm_mul, norm_mul, norm_I]
      have := mul_le_mul n2 ny (norm_nonneg _) zero_le_one
      norm_num at this ⊢; linarith
    · refine (over η 3 _).trans ?_
      rw [norm_mul, norm_mul, norm_I]; norm_num at n2 ⊢; linarith
    · rw [norm_mul]; norm_num at n1 ⊢; linarith
  obtain ⟨L', hL'⟩ := damped 2 b0 d bd
  refine ⟨w, L', hL', fun η h => ?_⟩
  have h0 : (η : ℂ) ≠ 0 := by exact_mod_cast h
  simp only [hw]; field_simp; ring

/-- **The correction grows like the logarithm**, whatever it is at the start. After -2 log (-η) is
    taken out, a number is left. -/
theorem grows (e : Usual Γ Ω a) (a0 : a < 0) (a1 : -1 ≤ a) : ∃ L : ℝ, Tendsto (fun η => correction width Γ Ω η + 2 * Real.log (-η)) (𝓝[<] 0) (𝓝 L) := by
  obtain ⟨y, L, hL, hy⟩ := quartic e a0 a1
  obtain ⟨w, L', hL', hw⟩ := square e a0 a1
  have neg : ∀ᶠ η in 𝓝[<] (0 : ℝ), η ∈ Ioo (-1 : ℝ) 0 := Ioo_mem_nhdsLT (by norm_num)
  have id0 : Tendsto (fun η : ℝ => η) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have small : Tendsto (fun η : ℝ => η * Real.log (-η) * η) (𝓝[<] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using id0.abs)
    filter_upwards [neg] with η h
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (log_le h)
  have ry := (continuous_re.tendsto L).comp hL
  have rw' := (continuous_re.tendsto L').comp hL'
  have q := (id0.pow 2).const_add 1
  have lim := ((small.mul (((id0.pow 2).const_mul 4).const_add 6)).neg.sub (q.mul rw')).sub (((q.pow 2).mul ry).const_mul (3 / 2))
  refine ⟨_, lim.congr' ?_⟩
  filter_upwards [neg] with η h
  have h0 : η ≠ 0 := h.2.ne
  have r1 : (Γ η).re = η ^ 4 * (8 / 3 * Real.log (-η) + (y η).re) := by
    have e : Γ η = ((η ^ 4 * (8 / 3 * Real.log (-η)) : ℝ) : ℂ) + ((η ^ 4 : ℝ) : ℂ) * y η + ((η ^ 4 * (1 / (6 * η ^ 3) + 5 / (3 * η)) : ℝ) : ℂ) * I := by
      rw [hy η h0]; push_cast; ring
    rw [e]; simp only [add_re, re_ofReal_mul, ofReal_re, I_re]; ring
  have r2 : (Ω η).re = η ^ 2 * (-2 * Real.log (-η) + (w η).re) := by
    have e : Ω η = ((η ^ 2 * (-2 * Real.log (-η)) : ℝ) : ℂ) + ((η ^ 2 : ℝ) : ℂ) * w η := by rw [hw η h0]; push_cast; ring
    rw [e]; simp only [add_re, re_ofReal_mul, ofReal_re]; ring
  have p : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [correction, width_re, r1, r2, Function.comp]
  field_simp; ring

/-- So it has no bound, for any start. -/
theorem no_bound (e : Usual Γ Ω a) (a0 : a < 0) (a1 : -1 ≤ a) : Tendsto (correction width Γ Ω) (𝓝[<] 0) atTop := by
  obtain ⟨L, hL⟩ := grows e a0 a1
  have n : Tendsto (fun η : ℝ => -η) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun η : ℝ => η) (𝓝[<] 0) (𝓝 0)).neg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η h
    exact neg_pos.mpr (mem_Iio.mp h)
  have l : Tendsto (fun η : ℝ => 2 * -Real.log (-η)) (𝓝[<] 0) atTop := (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp n)).const_mul_atTop (by norm_num)
  exact (hL.add_atTop l).congr fun η => by ring

#print axioms quartic
#print axioms square
#print axioms grows
#print axioms no_bound
#print axioms width_is
#print axioms energy_is
end Logarithm
