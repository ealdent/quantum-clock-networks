import TorusSharpUnitary

/-! # Number states and the derivative of their coherent amplitudes -/
noncomputable section
namespace ADM.Quantum.Sharp
open AntiWick
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- The normalized occupation vector of the single mode. -/
def number (n : ℕ) : Fock Unit := AntiWick.basis Unit (Multiset.replicate n ())

/-- Creation plus annihilation on an occupation vector. The second term vanishes at zero. -/
def ladder (n : ℕ) : Fock Unit :=
  (Real.sqrt (↑n + 1) : ℂ) • number (n+1) + (Real.sqrt ↑n : ℂ) • number (n-1)

theorem vector_number (z : ℂ) (n : ℕ) :
    ⟪vector z, number n⟫_ℂ =
      (Real.exp (-(‖z‖^2)/2) : ℂ) * (conj z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) := by
  simp [number, vector, phi, Bargmann.coherentCoeff, mono_prod, Bargmann.weight,
    Multiset.count_replicate_self, -Complex.ofReal_exp]

private def factor (n : ℕ) : ℂ := (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹

private theorem factor_up (n : ℕ) :
    (Real.sqrt (↑n + 1) : ℂ) * factor (n+1) = factor n := by
  have hp : (Real.sqrt (↑n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [factor, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity),
    Complex.ofReal_mul, mul_inv, mul_inv_cancel_left₀ hp, factor]

private theorem factor_down (n : ℕ) :
    (Real.sqrt ↑n : ℂ) * factor (n-1) = (n : ℂ) * factor n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, Nat.cast_succ, ← factor_up n, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl

private theorem imaginary_number (p : ℝ) (n : ℕ) :
    ⟪vector ((↑(-p) : ℂ) * Complex.I), number n⟫_ℂ =
      factor n * (((p : ℂ) * Complex.I)^n * (Real.exp (-(p^2)/2) : ℂ)) := by
  have hn : ‖(↑(-p) : ℂ) * Complex.I‖^2 = p^2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [vector_number, hn, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul_neg, factor]
  ring

/-- The negative imaginary label gives the positive Fourier phase after conjugation. -/
theorem vector_number_deriv (n : ℕ) (p : ℝ) :
    HasDerivAt (fun q : ℝ => ⟪vector ((↑(-q) : ℂ) * Complex.I), number n⟫_ℂ)
      (Complex.I * ⟪vector ((↑(-p) : ℂ) * Complex.I), ladder n⟫_ℂ) p := by
  have hg : HasDerivAt (fun q : ℝ => Real.exp (-(q^2)/2))
      (-p * Real.exp (-(p^2)/2)) p := by
    apply ((((hasDerivAt_id' p).fun_pow 2).neg.div_const 2).exp).congr_deriv
    norm_num
    ring
  have hz : HasDerivAt (fun q : ℝ => (q : ℂ) * Complex.I) Complex.I p := by
    simpa using (hasDerivAt_id' p).ofReal_comp.mul_const Complex.I
  simp only [ladder, inner_add_right, inner_smul_right, imaginary_number]
  apply (((hz.fun_pow n).mul hg.ofReal_comp).const_mul (factor n)).congr_deriv
  rw [← mul_assoc _ (factor (n+1)), ← mul_assoc _ (factor (n-1)), factor_up, factor_down,
    pow_succ, Complex.ofReal_mul, Complex.ofReal_neg,
    show -(p : ℂ) = Complex.I * ((p : ℂ) * Complex.I) by
      rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]]
  ring

#print axioms vector_number
#print axioms vector_number_deriv

end ADM.Quantum.Sharp
