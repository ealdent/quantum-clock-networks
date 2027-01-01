import WickRadiusPower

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
Rapid mode decay suffices for all finite powers to act on the vacuum.
One nonzero all-creation amplitude nevertheless forces the strong Taylor
terms to grow without bound at every nonzero real or complex argument.
-/

namespace Radius

theorem factorial_growth {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => r^n * √(n.factorial:ℝ)) atTop atTop := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2/r)^2)
  let u (n : ℕ) := r^n * √(n.factorial:ℝ)
  have hu (n : ℕ) : 0 < u n := by
    unfold u
    have hn := Nat.factorial_pos n
    positivity
  have hs (n : ℕ) (hn : N ≤ n) : 2 * u n ≤ u (n+1) := by
    have hv : (N:ℝ) ≤ n := by exact_mod_cast hn
    have he : 2 ≤ √((n:ℝ)+1) * r :=
      (div_le_iff₀ hr).mp (Real.le_sqrt_of_sq_le (by linarith))
    apply (mul_le_mul_of_nonneg_right he (hu n).le).trans
    apply le_of_eq
    unfold u
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity), pow_succ]
    ring
  have hb (n : ℕ) : 2^n * u N ≤ u (n+N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans
        (hs _ (Nat.le_add_left _ _))
  apply (tendsto_add_atTop_iff_nat (f := u) N).mp
  exact tendsto_atTop_mono hb ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).atTop_mul_const (hu N))

theorem scalar_lower {x a : ℝ} (n : ℕ) :
    (x*a)^n * √(n.factorial:ℝ) =
      x^n / (n.factorial:ℝ) * (a^n * (√(n.factorial:ℝ))^3) := by
  have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [show (√(n.factorial:ℝ))^3 = √(n.factorial:ℝ) * (n.factorial:ℝ) by
    rw [pow_succ', Real.sq_sqrt (Nat.cast_nonneg _)]]
  field_simp
  ring

end Radius

variable (e : Catalog) (c t : ℝ) (B : Coeffs e) (h : Rapid e B)
  (g : Ordered e) (hg : B g allUp ≠ 0) (α : ℂ) (ha : α ≠ 0)
include hg ha

theorem vacuum_taylor_tendsto :
    Tendsto (fun n : ℕ =>
      ‖(α^n / (n.factorial:ℂ)) • ((action e c t B h ^ n)
        (promote e c t (vacuum e c t))).val‖) atTop atTop := by
  apply tendsto_atTop_mono _ (Radius.factorial_growth
    (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hg)))
  intro n
  rw [norm_smul, norm_div, norm_pow, Complex.norm_natCast,
    Radius.scalar_lower (x := ‖α‖) (a := ‖B g allUp‖) n]
  exact mul_le_mul_of_nonneg_left (vacuum_power_lower e c t B h g n) (by positivity)

theorem vacuum_taylor_not_zero :
    ¬ Tendsto (fun n : ℕ =>
      (α^n / (n.factorial:ℂ)) • ((action e c t B h ^ n)
        (promote e c t (vacuum e c t))).val) atTop (𝓝 0) := by
  intro ht
  exact not_tendsto_nhds_of_tendsto_atTop
    (vacuum_taylor_tendsto e c t B h g hg α ha) _ ht.norm

theorem vacuum_taylor_not_summable :
    ¬ Summable (fun n : ℕ =>
      (α^n / (n.factorial:ℂ)) • ((action e c t B h ^ n)
        (promote e c t (vacuum e c t))).val) :=
  fun hs => vacuum_taylor_not_zero e c t B h g hg α ha hs.tendsto_atTop_zero

#print axioms vacuum_power_lower
#print axioms vacuum_taylor_tendsto
#print axioms vacuum_taylor_not_zero
#print axioms vacuum_taylor_not_summable

end ADM.Quantum.HJ.Flow.DeSitter.Torus.Wick
