import TorusGravitonEdgeInvertRays

/-! # Recovering the frequency and both endpoints from two harmonics -/

namespace ADM.Quantum.Osgood.Pair.Edge
open Real (exp sin cos)
set_option maxHeartbeats 1200000

variable {k x t l y u : ℝ}

private theorem sin_injective_window {a b : ℝ}
    (ha : |a| < Real.pi / 2) (hb : |b| < Real.pi / 2) (he : sin a = sin b) : a = b :=
  Real.injOn_sin (abs_le.mp ha.le) (abs_le.mp hb.le) he

private theorem zero_duration (hk : k ≠ 0) (ha : |angle k x t| < Real.pi / 2)
    (hc : cc k x t = 0) : x = t := by
  have he : sin (angle k x t) = 0 :=
    (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne')
  have hz : angle k x t = 0 :=
    sin_injective_window ha (by simpa using Real.pi_div_two_pos) (he.trans Real.sin_zero.symm)
  exact neg_injective (Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hk)))

private theorem cc_twice (k x t : ℝ) :
    cc (2 * k) x t = 2 * cos (angle k x t) * cc k x t := by
  unfold cc
  rw [show angle (2 * k) x t = 2 * angle k x t from mul_assoc _ _ _, Real.sin_two_mul]
  ring

private theorem aa_gap (k x t : ℝ) :
    cos (angle k x t) * aa k x t - aa (2 * k) x t = exp (x - t) * sin (angle k x t) ^ 2 := by
  unfold aa
  rw [show angle (2 * k) x t = 2 * angle k x t from mul_assoc _ _ _,
    Real.cos_two_mul', Real.sin_two_mul, ← div_div]
  ring

/-- Since both cosines are positive, comparing the lower left entries
at the two frequencies fixes the cosine and equates the two signs. -/
private theorem match_signs {c d C D s r : ℝ} (hC : 0 < C) (hD : 0 < D) (hd : d ≠ 0)
    (hs : |s| = 1) (hr : |r| = 1) (h₁ : c = s * d) (h₂ : 2 * C * c = r * (2 * D * d)) :
    C = D ∧ s = r := by
  have h : C * s = D * r := by
    apply mul_right_cancel₀ hd
    rw [h₁] at h₂
    linear_combination h₂ / 2
  have e := congrArg abs h
  rw [abs_mul, abs_mul, hs, hr, abs_of_pos hC, abs_of_pos hD, mul_one, mul_one] at e
  rw [e] at h
  exact ⟨e, mul_left_cancel₀ hD.ne' h⟩

/-- Six complex readings distinguish signed frequency and ordered endpoints
on the open half-period window, except for the common identity transfer. -/
theorem identify (hk : k ≠ 0) (hl : l ≠ 0)
    (ha : |angle k x t| < Real.pi / 2) (hb : |angle l y u| < Real.pi / 2) :
    SamePhase k x t l y u ∧ SamePhase (2 * k) x t (2 * l) y u ↔
      (k = l ∧ x = y ∧ t = u) ∨ (x = t ∧ y = u) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨s, hs, ha₁, _, hc₁, _⟩ := h₁.transfer_sign hk hl
    by_cases hz : cc l y u = 0
    · rw [hz, mul_zero] at hc₁
      exact .inr ⟨zero_duration hk ha hc₁, zero_duration hl hb hz⟩
    left
    obtain ⟨r, hr, ha₂, _, hc₂, _⟩ :=
      h₂.transfer_sign (mul_ne_zero two_ne_zero hk) (mul_ne_zero two_ne_zero hl)
    rw [cc_twice, cc_twice] at hc₂
    obtain ⟨hcos, rfl⟩ := match_signs (Real.cos_pos_of_mem_Ioo (abs_lt.mp ha))
      (Real.cos_pos_of_mem_Ioo (abs_lt.mp hb)) hz hs hr hc₁ hc₂
    have hsq : sin (angle k x t) ^ 2 = sin (angle l y u) ^ 2 := by
      rw [Real.sin_sq, Real.sin_sq, hcos]
    have hn : sin (angle l y u) ≠ 0 := right_ne_zero_of_mul hz
    -- The positive gap rules out a common minus sign and gives the time difference.
    have hdiff : exp (x - t) = s * exp (y - u) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hn)
      rw [mul_assoc, ← aa_gap l y u, ← hsq, ← aa_gap, ha₁, ha₂, hcos]
      ring
    have spos : 0 < s := pos_of_mul_pos_left (hdiff ▸ Real.exp_pos _) (Real.exp_pos _).le
    rw [abs_of_pos spos] at hs
    subst s
    rw [one_mul] at hdiff hc₁
    -- The magnitude of the lower left entry gives the time sum.
    have hsum := congrArg abs hc₁
    simp only [cc, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq] at hsum
    have htotal := Real.exp_injective (mul_right_cancel₀ (abs_ne_zero.mpr hn) hsum)
    have hdelta := Real.exp_injective hdiff
    have ex : x = y := by linarith only [htotal, hdelta]
    have et : t = u := by linarith only [htotal, hdelta]
    subst y u
    refine ⟨?_, rfl, rfl⟩
    -- With the endpoints fixed, the signed sine gives the signed frequency.
    have he := sin_injective_window ha hb (mul_left_cancel₀ (neg_ne_zero.mpr
      (Real.exp_pos (x + t)).ne') hc₁)
    have hθ : angle l x t ≠ 0 := fun h => hn (h.symm ▸ Real.sin_zero)
    exact mul_right_cancel₀ (right_ne_zero_of_mul hθ) he
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [SamePhase]
    · simp [SamePhase, phase_self]

#print axioms identify

end ADM.Quantum.Osgood.Pair.Edge
