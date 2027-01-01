import WickRadius

noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open ADM.Gowdy.Operator.Spectrum
open ADM.Gowdy.Operator.Spectrum.Occupation (Pattern vector word)

/-!
Even scalar vacuum moments square the power norm. The binomial bound on
the doubled factorial transfers the strong Taylor divergence to the
characteristic function, where cancellation of vectors is no longer at issue.
-/

variable (e : Catalog) (c t : ℝ) (B : Coeffs e) (h : Rapid e B)

namespace Radius

theorem adjoint_powers (hh : Hermitian e B) (x y : fast e c t) (n : ℕ) :
    ⟪x, (action e c t B h ^ n) y⟫_ℂ = ⟪(action e c t B h ^ n) x, y⟫_ℂ := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← action_symmetric e c t B h hh, ih,
      ← Module.End.mul_apply, ← pow_succ, pow_succ']

theorem factorial_bound (n : ℕ) :
    ((2*n).factorial:ℝ) ≤ (2:ℝ)^(2*n) * ((n.factorial:ℝ)^2) := by
  have h₁ : (2*n).factorial ≤ (2:ℕ)^(2*n) * (n.factorial^2) := by
    rw [two_mul, ← Nat.add_choose_mul_factorial_mul_factorial, sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  exact_mod_cast h₁

theorem doubled_bound {r u : ℝ} (n : ℕ) :
    ((r/2)^n / (n.factorial:ℝ) * u)^2 ≤ r^(2*n) / ((2*n).factorial:ℝ) * u^2 := by
  have hp : 0 < ((2*n).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_pow, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm n 2, div_div]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply div_le_div_of_nonneg_left _ hp (factorial_bound n)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg r) _

end Radius

theorem vacuum_even_moment (hh : Hermitian e B) (n : ℕ) :
    ⟪state e c t, (Radius.stateAt e c t B h (2*n)).val⟫_ℂ =
      (‖(Radius.stateAt e c t B h n).val‖:ℂ)^2 := by
  let x := promote e c t (vacuum e c t)
  have hx : x.val = state e c t := vacuum_val e c t
  rw [← hx]
  change ⟪x, (action e c t B h ^ (2*n)) x⟫_ℂ = (‖(action e c t B h ^ n) x‖:ℂ)^2
  rw [two_mul, pow_add, Module.End.mul_apply,
    Radius.adjoint_powers e c t B h hh x, inner_self_eq_norm_sq_to_K]
  rfl

theorem vacuum_even_tendsto (hh : Hermitian e B) (g : Ordered e) (hg : B g allUp ≠ 0)
    (α : ℂ) (ha : α ≠ 0) :
    Tendsto (fun n : ℕ =>
      ‖(α^(2*n) / ((2*n).factorial:ℂ)) *
        ⟪state e c t, (Radius.stateAt e c t B h (2*n)).val⟫_ℂ‖) atTop atTop := by
  have ht := vacuum_taylor_tendsto e c t B h g hg (α/2) (div_ne_zero ha two_ne_zero)
  apply tendsto_atTop_mono _ ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht)
  intro n
  simp only [Function.comp_apply, norm_smul, norm_div, norm_pow, Complex.norm_natCast,
    Complex.norm_ofNat, vacuum_even_moment e c t B h hh, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact Radius.doubled_bound n

#print axioms vacuum_even_moment
#print axioms vacuum_even_tendsto

end ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
