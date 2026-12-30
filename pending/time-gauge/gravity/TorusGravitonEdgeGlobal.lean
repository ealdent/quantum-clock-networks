import TorusGravitonEdgeInvert

/-! # Unrestricted recovery from two pairs of harmonics -/

namespace ADM.Quantum.Osgood.Pair.Edge
open Real (exp sin cos)
set_option maxHeartbeats 1200000

variable {k x t l y u : ℝ}

private theorem cc_double (k x t : ℝ) :
    cc (2 * k) x t = 2 * cos (angle k x t) * cc k x t := by
  unfold cc
  rw [show angle (2 * k) x t = 2 * angle k x t from mul_assoc _ _ _, Real.sin_two_mul]
  ring

private theorem aa_double_gap (k x t : ℝ) :
    cos (angle k x t) * aa k x t - aa (2 * k) x t = exp (x - t) * sin (angle k x t) ^ 2 := by
  unfold aa
  rw [show angle (2 * k) x t = 2 * angle k x t from mul_assoc _ _ _,
    Real.cos_two_mul', Real.sin_two_mul, ← div_div]
  ring

/-- Away from a zero lower-left entry, the two harmonics determine both
ordered endpoints and the signed frequency, even when the cosine vanishes. -/
theorem identify_of_cc_ne_zero (hk : k ≠ 0) (hl : l ≠ 0) (hc : cc l y u ≠ 0)
    (h₁ : SamePhase k x t l y u) (h₂ : SamePhase (2 * k) x t (2 * l) y u) :
    k = l ∧ x = y ∧ t = u := by
  obtain ⟨s, hs, ha₁, _, hc₁, _⟩ := h₁.transfer_sign hk hl
  obtain ⟨r, hr, ha₂, _, hc₂, _⟩ :=
    h₂.transfer_sign (mul_ne_zero two_ne_zero hk) (mul_ne_zero two_ne_zero hl)
  -- Cancel only the nonzero lower-left entry, never a cosine.
  have hcos : cos (angle k x t) * s = r * cos (angle l y u) := by
    apply mul_right_cancel₀ hc
    rw [cc_double, cc_double, hc₁] at hc₂
    linear_combination hc₂ / 2
  have hsq : sin (angle k x t) ^ 2 = sin (angle l y u) ^ 2 := by
    have he := congrArg abs hcos
    rw [abs_mul, abs_mul, hs, hr, mul_one, one_mul] at he
    rw [Real.sin_sq, Real.sin_sq, (sq_eq_sq_iff_abs_eq_abs _ _).mpr he]
  have hn : sin (angle l y u) ≠ 0 := right_ne_zero_of_mul hc
  -- The gap fixes the second sign and the endpoint difference.
  have hdiff : exp (x - t) = r * exp (y - u) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_assoc, ← aa_double_gap l y u, ← hsq, ← aa_double_gap, ha₁, ha₂,
      ← mul_assoc, hcos]
    ring
  have hrpos : 0 < r := pos_of_mul_pos_left (hdiff ▸ Real.exp_pos _) (Real.exp_pos _).le
  rw [abs_of_pos hrpos] at hr
  subst r
  rw [one_mul] at hdiff hcos
  -- Taking absolute values removes the remaining sign from the endpoint sum.
  have hsum := congrArg abs hc₁
  simp only [cc, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), hs, one_mul,
    (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq] at hsum
  have htotal := Real.exp_injective (mul_right_cancel₀ (abs_ne_zero.mpr hn) hsum)
  have hdelta := Real.exp_injective hdiff
  have ex : x = y := by linarith only [htotal, hdelta]
  have et : t = u := by linarith only [htotal, hdelta]
  subst y u
  refine ⟨?_, rfl, rfl⟩
  -- Both trigonometric factors carry the same sign. The remaining term
  -- of aa has nonzero numerator, so it recovers the signed denominator.
  have hsin : sin (angle k x t) = s * sin (angle l x t) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (Real.exp_pos (x + t)).ne')
    rw [mul_left_comm]
    exact hc₁
  have hs2 : s * s = 1 := by
    simpa only [sq, one_mul] using (sq_eq_sq_iff_abs_eq_abs s 1).mpr (hs.trans abs_one.symm)
  have hcos' : cos (angle k x t) = s * cos (angle l x t) := by
    rw [← hcos, mul_left_comm, hs2, mul_one]
  have he : exp x * (s * sin (angle l x t)) / k = exp x * (s * sin (angle l x t)) / l := by
    unfold aa at ha₁
    rw [hcos', hsin] at ha₁
    linear_combination ha₁
  have hs0 : s ≠ 0 := fun e => by simp [e] at hs
  have hnum := mul_ne_zero (Real.exp_pos x).ne' (mul_ne_zero hs0 hn)
  exact (mul_left_cancel₀ hnum ((div_eq_div_iff hk hl).mp he)).symm

/-- Infinite descent for the only arithmetic obstruction to simultaneous resonance. -/
private theorem sq_twice_sq {m n : ℤ} (h : m ^ 2 = 2 * n ^ 2) : n = 0 := by
  by_contra hn
  have hm : Even (m ^ 2) := by rw [h]; exact even_two_mul _
  obtain ⟨a, ha⟩ := (Int.even_pow.mp hm).1
  have he : n ^ 2 = 2 * a ^ 2 := by
    rw [ha] at h
    linarith only [h]
  have hlt : (n ^ 2).toNat < (m ^ 2).toNat := by
    have hpos := sq_pos_of_ne_zero hn
    omega
  have hz := sq_twice_sq he
  rw [hz] at he
  exact hn (by simpa using he)
termination_by (m ^ 2).toNat

/-- The fundamental and its √2 multiple can be resonant together only
for a zero duration. Their integer multiples of π would satisfy m² = 2n². -/
private theorem joint_zero_duration (hk : k ≠ 0) (hc : cc k x t = 0)
    (hc' : cc (Real.sqrt 2 * k) x t = 0) : x = t := by
  have hsin {f : ℝ} (h : cc f x t = 0) : sin (angle f x t) = 0 :=
    (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne')
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (hsin hc)
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (hsin hc')
  rw [show angle (Real.sqrt 2 * k) x t = Real.sqrt 2 * angle k x t from mul_assoc _ _ _,
    ← hn, ← mul_assoc] at hm
  have he := mul_right_cancel₀ Real.pi_ne_zero hm
  have hs : (m : ℝ) ^ 2 = 2 * (n : ℝ) ^ 2 := by
    rw [he, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hz : n = 0 := sq_twice_sq (m := m) (by exact_mod_cast hs)
  rw [hz, Int.cast_zero, zero_mul] at hn
  exact neg_injective (Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hn.symm).resolve_left hk)))

/-- Twelve phase readings recover the signed frequency and both ordered
endpoints with no duration bound, up to the common zero-duration transfer. -/
theorem global_identify (hk : k ≠ 0) (hl : l ≠ 0) :
    SamePhase k x t l y u ∧ SamePhase (2 * k) x t (2 * l) y u ∧
    SamePhase (Real.sqrt 2 * k) x t (Real.sqrt 2 * l) y u ∧
    SamePhase (2 * (Real.sqrt 2 * k)) x t (2 * (Real.sqrt 2 * l)) y u ↔
      (k = l ∧ x = y ∧ t = u) ∨ (x = t ∧ y = u) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    by_cases hc : cc l y u = 0
    · have hs : Real.sqrt 2 ≠ 0 := by positivity
      have hk' := mul_ne_zero hs hk
      have hl' := mul_ne_zero hs hl
      by_cases hc' : cc (Real.sqrt 2 * l) y u = 0
      · obtain ⟨s, _, _, _, hc₁, _⟩ := h₁.transfer_sign hk hl
        obtain ⟨r, _, _, _, hc₃, _⟩ := h₃.transfer_sign hk' hl'
        rw [hc, mul_zero] at hc₁
        rw [hc', mul_zero] at hc₃
        exact .inr ⟨joint_zero_duration hk hc₁ hc₃, joint_zero_duration hl hc hc'⟩
      · obtain ⟨he, ex, et⟩ := identify_of_cc_ne_zero hk' hl' hc' h₃ h₄
        exact .inl ⟨mul_left_cancel₀ hs he, ex, et⟩
    · exact .inl (identify_of_cc_ne_zero hk hl hc h₁ h₂)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [SamePhase]
    · simp [SamePhase, phase_self]

#print axioms identify_of_cc_ne_zero
#print axioms global_identify

end ADM.Quantum.Osgood.Pair.Edge
