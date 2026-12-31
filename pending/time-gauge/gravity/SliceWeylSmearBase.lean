import SliceWeylScalar

/-! # A compact scalar profile and the vanishing of its differentiated Fourier sums -/
noncomputable section
namespace ADM.Slice.Tidal.Smear
open WaveSharp MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {δ : ℝ}

structure Profile (δ : ℝ) where
  a : ℤ → ℝ
  nonneg : ∀ n, 0 ≤ a n
  zero : a 0 = 1
  one : 0 < a 1
  even : ∀ n, a (-n) = a n
  summable : Summable a
  fourth : Summable (fun n : ℤ => |(n:ℝ)| ^ 4 * a n)
  vanish : ∀ x : ℝ, δ < |Real.sin (x/2)| →
    ∑' n : ℤ, (a n : ℂ) * phase (n*x) = 0

namespace Profile
variable (p : Profile δ) {j : ℕ}

theorem power_real (hj : j ≤ 4) :
    Summable (fun n : ℤ => |(n:ℝ)| ^ j * p.a n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (p.nonneg n))
    (fun n => ?_) (p.summable.add p.fourth)
  change |(n:ℝ)| ^ j * p.a n ≤ p.a n + |(n:ℝ)| ^ 4 * p.a n
  have hp := p.nonneg n
  rcases le_total |(n:ℝ)| 1 with h|h
  · exact (mul_le_of_le_one_left hp (pow_le_one₀ (abs_nonneg _) h)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hj) hp).trans
      (le_add_of_nonneg_left hp)

theorem power_sum (hj : j ≤ 4) :
    Summable (fun n : ℤ => (n:ℂ)^j * (p.a n:ℂ)) := by
  refine Summable.of_norm_bounded (p.power_real hj) fun n => ?_
  rw [norm_mul,norm_pow,← Complex.ofReal_intCast,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (p.nonneg n)]

theorem power_phase_sum (hj : j ≤ 4) (x : ℝ) :
    Summable (fun n : ℤ => ((n:ℂ)^j * (p.a n:ℂ)) * phase (n*x)) := by
  refine Summable.of_norm_bounded (p.power_sum hj).norm fun n => ?_
  rw [norm_mul,phase_norm,mul_one]

theorem power_deriv (hj : j+1 ≤ 4) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑' n : ℤ, ((n:ℂ)^j * (p.a n:ℂ)) * phase (n*y))
      ((∑' n : ℤ, ((n:ℂ)^(j+1) * (p.a n:ℂ)) * phase (n*x)) * Complex.I) x := by
  rw [← tsum_mul_right]
  refine hasDerivAt_tsum (g:=fun (n : ℤ) (y : ℝ) =>
      ((n:ℂ)^j * (p.a n:ℂ)) * phase (n*y))
    (g':=fun (n : ℤ) (y : ℝ) => ((n:ℂ)^(j+1) * (p.a n:ℂ)) * phase (n*y) * Complex.I)
    (y₀:=0) (p.power_sum hj).norm ?_ ?_ (p.power_phase_sum (by omega) 0) x
  · intro n y
    convert (phase_deriv n y).const_mul ((n:ℂ)^j * (p.a n:ℂ)) using 1
    ring
  · intro n y
    rw [norm_mul,norm_mul,Complex.norm_I,phase_norm,mul_one,mul_one]

/-- Differentiate only on the open exterior of the support. -/
theorem power_zero (hj : j ≤ 4) (x : ℝ) (hx : δ < |Real.sin (x/2)|) :
    ∑' n : ℤ, ((n:ℂ)^j * (p.a n:ℂ)) * phase (n*x) = 0 := by
  induction j generalizing x with
  | zero => simpa only [pow_zero,one_mul] using p.vanish x hx
  | succ j ih =>
    have hz : (fun y : ℝ => ∑' n : ℤ, ((n:ℂ)^j * (p.a n:ℂ)) * phase (n*y))
        =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      have hc : Continuous (fun y : ℝ => |Real.sin (y/2)|) := by fun_prop
      exact (hc.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => ih (by omega) y hy
    have d := (p.power_deriv hj x).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq hz)
    exact (mul_eq_zero.mp d).resolve_right Complex.I_ne_zero

end Profile

#print axioms Profile.power_real
#print axioms Profile.power_sum
#print axioms Profile.power_deriv
#print axioms Profile.power_zero
end ADM.Slice.Tidal.Smear
