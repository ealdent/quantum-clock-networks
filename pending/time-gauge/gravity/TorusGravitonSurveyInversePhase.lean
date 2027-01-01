import TorusGravitonSurveyCircle

/-! # Two incommensurate phase steps recover a signed real lag -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open scoped Classical Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

theorem signature_continuous :
    ContinuousOn signature {p : Scene | ‖p.2‖ = 1} := by
  apply continuousOn_pi.mpr
  intro j
  let f : Scene → ℝ × ℝ × ℂ := fun p =>
    (p.1.2.1,p.1.2.2,p.2 ^ multiple j * turn (offset j * lag p.1))
  have hx : Continuous (fun p : Scene => p.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have ht : Continuous (fun p : Scene => p.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hk : Continuous (fun p : Scene => p.1.1) := continuous_fst.comp continuous_fst
  have hl : Continuous (fun p : Scene => lag p.1) :=
    hk.mul ((Real.continuous_exp.comp hx.neg).sub (Real.continuous_exp.comp ht.neg))
  have hr : Continuous (fun p : Scene => turn (offset j * lag p.1)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hl)))
  have hf : Continuous f := hx.prodMk (ht.prodMk ((continuous_snd.pow _).mul hr))
  change ContinuousOn ((fun p : ℝ × ℝ × ℂ => profile p.1 p.2.1 p.2.2) ∘ f)
    {p : Scene | ‖p.2‖ = 1}
  refine profile_continuous.comp hf.continuousOn ?_
  intro p hp
  change ‖p.2‖ = 1 at hp
  change ‖p.2 ^ multiple j * turn (offset j * lag p.1)‖ = 1
  rw [norm_mul,norm_pow,hp,one_pow,turn_unit,one_mul]

private theorem twice_square {m n : ℤ} (h : m ^ 2 = 2 * n ^ 2) : n = 0 := by
  by_contra hn
  have hm : Even (m ^ 2) := by rw [h]; exact even_two_mul _
  obtain ⟨a,ha⟩ := (Int.even_pow.mp hm).1
  have he : n ^ 2 = 2 * a ^ 2 := by rw [ha] at h; linarith only [h]
  have hlt : (n ^ 2).toNat < (m ^ 2).toNat := by
    have hpos := sq_pos_of_ne_zero hn
    omega
  have hz := twice_square he
  rw [hz] at he
  exact hn (by simpa using he)
termination_by (m ^ 2).toNat

private theorem turn_sine {u : ℝ} (h : turn u ^ 2 = 1) : Real.sin (-2*u) = 0 := by
  have hi : (turn u).im = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm) with h₁|h₁ <;> simp [h₁]
  have he : turn u = Complex.exp ((↑(-2*u:ℝ):ℂ) * Complex.I) := by
    unfold turn
    congr 1
    push_cast
    ring
  rwa [he,Complex.exp_ofReal_mul_I_im] at hi

/-- The first three or the alternative three phases are nondegenerate
at every nonzero lag, with no bound on its magnitude. -/
theorem resonance {u : ℝ} (h : turn u ^ 2 = 1)
    (h' : turn (Real.sqrt 2 * u) ^ 2 = 1) : u = 0 := by
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp (turn_sine h)
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp (turn_sine h')
  have he : (m:ℝ) = Real.sqrt 2 * (n:ℝ) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [mul_assoc,hm,hn]
    ring
  have he' : (m:ℝ)^2 = 2*(n:ℝ)^2 := by
    rw [he,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hz : n = 0 := twice_square (m:=m) (by exact_mod_cast he')
  rw [hz,Int.cast_zero,zero_mul] at hn
  linarith

private theorem turn_difference {u v : ℝ} (h : turn u = turn v) : turn (u-v) ^ 2 = 1 := by
  have he : turn (u-v) = 1 := by
    apply mul_right_cancel₀ (show turn v ≠ 0 from Complex.exp_ne_zero _)
    rw [← turn_add,sub_add_cancel,h,one_mul]
  rw [he,one_pow]

theorem turn_injective_pair {u v : ℝ} (h : turn u = turn v)
    (h' : turn (Real.sqrt 2*u) = turn (Real.sqrt 2*v)) : u = v := by
  apply sub_eq_zero.mp
  apply resonance (turn_difference h)
  rw [mul_sub]
  exact turn_difference h'

#print axioms signature_continuous
#print axioms resonance
#print axioms turn_injective_pair

end ADM.Quantum.Osgood.Pair.Survey
