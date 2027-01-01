import DustEquations

/-! # Uniform readings give powers of the unit-lapse normal

Only the zero coefficient of the lapse weight survives for a uniform
profile. This is an identity of waves before choosing a scalar product.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustSeries Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (u : Interaction) (Λ : ℝ) (p₀ : Wave)

theorem push_one (ψ : Wave) : push u Λ 1 1 0 ψ = -Complex.I • (H u Λ 1 ψ) := by
  rw [push, weight_0, mul_one, gen_apply, localH_const]

theorem push_one_tail (n : ℕ) : push u Λ 1 1 (n+1) = 0 := by
  have hb : B 1 = 0 := by simpa only [constR, map_one] using B_const 1
  rw [push, hb, weight_zero, mul_zero, map_zero]

theorem uniform_step (n : ℕ) :
    history u Λ 1 p₀ (n+1) =
      ((n : ℝ)+1)⁻¹ • (-Complex.I • (H u Λ 1 (history u Λ 1 p₀ n))) := by
  rw [history, radial_succ, DustSeries.act, sum_eq_single (0,n)]
  · rw [push_one]
  · rintro ⟨a,b⟩ h hne
    have e := mem_antidiagonal.mp h
    cases a with
    | zero =>
      simp only [zero_add] at e
      exact False.elim (hne (Prod.ext rfl e))
    | succ a => rw [push_one_tail, LinearMap.zero_apply]
  · simp

theorem real_wave (r : ℝ) (p : Wave) : r • p = (r : ℂ) • p := by
  apply Subtype.ext
  funext z
  change r • p.val z = (r : ℂ) * p.val z
  exact Complex.real_smul

theorem uniform_power (n : ℕ) :
    history u Λ 1 p₀ n =
      (((-Complex.I) ^ n) / (n.factorial : ℂ)) • ((H u Λ 1 ^ n) p₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [uniform_step, ih, map_smul, real_wave, smul_smul, smul_smul,
      pow_succ' (H u Λ 1), Module.End.mul_apply]
    congr 1
    rw [pow_succ', Nat.factorial_succ, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring

#print axioms push_one
#print axioms push_one_tail
#print axioms uniform_step
#print axioms uniform_power
end ADM.Quantum.Dust
