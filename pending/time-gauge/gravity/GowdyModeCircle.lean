import GowdyModePairReduced

/-! # Exact periodicity criterion for a real Gowdy Fourier pair

At a positive integer frequency, the obstruction is precisely the
oriented area of the two initial canonical vectors. Its value is the
same at every positive time. -/
noncomputable section
namespace ADM.Gowdy.Mode
set_option maxHeartbeats 950000

variable {k : ℕ} (m n : Mode (k:ℝ))

theorem pairPhi_periodic (a b t : ℝ) :
    Function.Periodic (fun x => m.pairPhi n a b (t,x)) (2 * Real.pi) := by
  intro x
  simp only [pairPhi, shape, mul_add, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

theorem pairGamma_jump (b d t x : ℝ) :
    m.pairGamma n b d (t,x+2*Real.pi) - m.pairGamma n b d (t,x) =
      -((k:ℝ) * m.angular n * Real.pi) := by
  simp only [pairGamma, moment, shape, mul_add, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi]
  ring

/-- The jump is dictated by the spatial constraint alone, independently
of the integration constant in the metric reconstruction. -/
theorem any_gamma_jump {a b t : ℝ} {γ : Field} (ht : 0 < t)
    (hγ : ∀ x, HasDerivAt (fun y => γ (t,y)) (flux (m.pairPhi n a b) (t,x)) x)
    (x : ℝ) :
    γ (t,x+2*Real.pi) - γ (t,x) = -((k:ℝ) * m.angular n * Real.pi) := by
  let D := fun y => γ (t,y) - m.pairGamma n b 0 (t,y)
  have hd (y : ℝ) : HasDerivAt D 0 y := by
    have h := (m.pairGamma_regular n b 0).x (t,y) ht
    rw [m.pairGamma_dx n a b 0 ht] at h
    have hs := (hγ y).sub h
    rw [sub_self] at hs
    exact hs
  have hc := is_const_of_deriv_eq_zero (f := D) (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) (x+2*Real.pi) x
  dsimp only [D] at hc
  linear_combination hc + m.pairGamma_jump n b 0 t x

theorem circle_iff (hk : 0 < k) (a b : ℝ) :
    (∃ γ : Field, Regular γ ∧ Reduced (m.pairPhi n a b) γ ∧
      ∀ t, 0 < t → Function.Periodic (fun x => γ (t,x)) (2*Real.pi)) ↔
      m.angular n = 0 := by
  constructor
  · rintro ⟨γ,hreg,hred,hper⟩
    have jump := m.any_gamma_jump n (a := a) (b := b) (γ := γ) (t := 1) zero_lt_one
      (fun x => by
        rw [← (hred (1,x) zero_lt_one).2.2]
        exact hreg.x (1,x) zero_lt_one) 0
    have eq : γ (1,0 + 2*Real.pi) = γ (1,0) := hper 1 zero_lt_one 0
    rw [eq, sub_self] at jump
    have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp jump.symm)).resolve_right
      Real.pi_ne_zero)).resolve_left hn
  · intro h
    refine ⟨m.pairGamma n b 0, m.pairGamma_regular n b 0, m.pairReduced n a b 0,
      fun t _ x => sub_eq_zero.mp ?_⟩
    simpa only [h, mul_zero, zero_mul, neg_zero] using m.pairGamma_jump n b 0 t x

/-- The two independent fundamental solutions cannot be used as the
cosine and sine amplitudes of a single compact periodic metric. -/
theorem fundamental_no_circle (hk : 0 < k) (a b : ℝ) :
    ¬ ∃ γ : Field, Regular γ ∧
      Reduced ((mode k 1 0).pairPhi (mode k 0 1) a b) γ ∧
      ∀ t, 0 < t → Function.Periodic (fun x => γ (t,x)) (2*Real.pi) := by
  rw [circle_iff _ _ hk]
  simp [angular]

#print axioms pairPhi_periodic
#print axioms pairGamma_jump
#print axioms any_gamma_jump
#print axioms circle_iff
#print axioms fundamental_no_circle
end ADM.Gowdy.Mode
