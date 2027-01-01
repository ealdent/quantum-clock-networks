import TorusGravitonEdgeFlowMode

/-! # Projective evolution of a real graviton mode

The real initial line gives a point of the unit circle. It solves the same
Riccati equation as the disk coordinate, now with arbitrary start time.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Real (exp)
set_option maxHeartbeats 1200000

variable {k q p r s : ℝ}

/-- Equal phases of nonzero real pairs mean equality of the underlying lines. -/
theorem ray_eq_iff_scale (hp : q ≠ 0 ∨ p ≠ 0) (hs : r ≠ 0 ∨ s ≠ 0) :
    ray q p = ray r s ↔ ∃ a : ℝ, a ≠ 0 ∧ r = a * q ∧ s = a * p := by
  rw [ray_eq_iff hp hs]
  constructor
  · intro h
    have he : ∃ a : ℝ, r = a * q ∧ s = a * p := by
      rcases hp with hq | hp
      · refine ⟨r / q, (div_mul_cancel₀ r hq).symm, ?_⟩
        field_simp
        linear_combination h
      · refine ⟨s / p, ?_, (div_mul_cancel₀ s hp).symm⟩
        field_simp
        linear_combination -h
    obtain ⟨a, hr, hsp⟩ := he
    refine ⟨a, ?_, hr, hsp⟩
    intro ha
    simp [hr, hsp, ha] at hs
  · rintro ⟨a, -, rfl, rfl⟩
    ring

/-- Joint continuity in signed frequency and both endpoint times. -/
theorem phase_continuous {z : ℝ × ℝ × ℝ} (hk : z.1 ≠ 0) (hp : q ≠ 0 ∨ p ≠ 0) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ => phase w.1 w.2.1 w.2.2 q p) z := by
  have hk2 : z.1 ^ 2 ≠ 0 := pow_ne_zero _ hk
  unfold phase ray
  refine ContinuousAt.div ?_ ?_ (ray_den_ne (transfer_ne hk z.2.1 z.2.2 hp))
  all_goals
    unfold aa bb cc dd angle
    fun_prop (disch := assumption)

theorem phase_continuousOn (hp : q ≠ 0 ∨ p ≠ 0) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => phase z.1 z.2.1 z.2.2 q p) {z | z.1 ≠ 0} :=
  fun z hz => (phase_continuous (z := z) hz hp).continuousWithinAt

private theorem ray_deriv {Q P : ℝ → ℝ} {t : ℝ}
    (hQ : HasDerivAt Q (k * exp (-3*t) * P t) t)
    (hP : HasDerivAt P (-k * exp t * Q t) t) (hne : Q t ≠ 0 ∨ P t ≠ 0) :
    HasDerivAt (fun u => ray (Q u) (P u))
      (-Complex.I * (2 * (A k t : ℂ) * ray (Q t) (P t) +
        (B k t : ℂ) * (1 + (ray (Q t) (P t))^2))) t := by
  let N (u : ℝ) := (Q u : ℂ) + Complex.I * P u
  let D (u : ℝ) := (Q u : ℂ) - Complex.I * P u
  have hd : D t ≠ 0 := ray_den_ne hne
  have hN : HasDerivAt N (-Complex.I * ((A k t : ℂ) * N t + (B k t : ℂ) * D t)) t := by
    refine (hQ.ofReal_comp.add (hP.ofReal_comp.const_mul Complex.I)).congr_deriv ?_
    simp only [N, D, A, B, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination ((k : ℂ) * exp (-3*t) * P t) * Complex.I_sq
  have hD : HasDerivAt D (Complex.I * ((A k t : ℂ) * D t + (B k t : ℂ) * N t)) t := by
    refine (hQ.ofReal_comp.sub (hP.ofReal_comp.const_mul Complex.I)).congr_deriv ?_
    simp only [N, D, A, B, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination ((k : ℂ) * exp (-3*t) * P t) * Complex.I_sq
  rw [show ray (Q t) (P t) = N t / D t from rfl]
  refine (hN.div hD hd).congr_deriv ?_
  field_simp
  ring

theorem phase_deriv (hk : k ≠ 0) (x t : ℝ) {q p : ℝ} (hp : q ≠ 0 ∨ p ≠ 0) :
    HasDerivAt (fun u => phase k x u q p)
      (-Complex.I * (2 * (A k t : ℂ) * phase k x t q p +
        (B k t : ℂ) * (1 + (phase k x t q p)^2))) t :=
  ray_deriv (position_deriv hk x t q p) (momentum_deriv hk x t q p) (transfer_ne hk x t hp)

#print axioms ray_eq_iff_scale
#print axioms phase_continuous
#print axioms phase_continuousOn
#print axioms phase_deriv

end ADM.Quantum.Osgood.Pair.Edge
