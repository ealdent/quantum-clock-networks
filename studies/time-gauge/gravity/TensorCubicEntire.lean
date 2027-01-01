import TensorCubicScan

/-! # Uniqueness of the conformal transform on rotated integer scales -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Scan

theorem zero_transform (hst : s < t) (hf : Continuous f) (c : ℝ)
    (hz : ∀ j : ℕ, 1 ≤ j → ∀ᶠ n : ℕ in atTop,
      transform s t c f (Real.sqrt ((n:ℝ)^2+(j:ℝ)^2)) = 0) :
    transform s t c f = 0 := by
  obtain ⟨D,d⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨R,v⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    (time_cont c).continuousOn
  refine WindowSampling.unique_tails (smooth hst.le hf c)
    (show 0 < |D| * |t-s| + 1 by positivity) (show 0 < |R|+1 by positivity) ?_ hz
  intro n x
  rw [iterates hst.le hf,transform,test]
  have p : (1:ℝ) ≤ (1+|x|)^3 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  calc
    _ ≤ |D| * (|R|+1)^n * |t-s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr₀
      have hr : r ∈ uIcc s t := Ioc_subset_Icc_self hr₀
      rw [norm_mul,oscillation_norm,mul_one,norm_mul,norm_pow]
      exact mul_le_mul ((d r hr).trans (le_abs_self _))
        (pow_le_pow_left₀ (norm_nonneg _) ((v r hr).trans ((le_abs_self _).trans
          (le_add_of_nonneg_right zero_le_one))) _) (by positivity) (by positivity)
    _ = |D| * |t-s| * (|R|+1)^n := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ (|R|+1)^n)) (le_mul_of_one_le_right (by positivity) p)

theorem moments_zero (hst : s ≤ t) (hf : Continuous f) (c : ℝ)
    (hz : transform s t c f = 0) (n : ℕ) :
    (∫ r in s..t, f r * (eta c r : ℂ)^n) = 0 := by
  have ht := congrFun (iterates hst hf c n) 0
  have he (n : ℕ) : iteratedDeriv n (0 : ℝ → ℂ) = 0 := by
    induction n with
    | zero => rw [iteratedDeriv_zero]
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact deriv_const' _
  rw [hz,he,Pi.zero_apply,transform,test] at ht
  have e : (∫ r in s..t, f r * time c r ^ n * oscillation c (12*0) r) =
      (12 * Complex.I)^n * ∫ r in s..t, f r * (eta c r : ℂ)^n := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp [oscillation,time,mul_pow]
    ring
  rw [e] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ (by simp))

theorem strict (c : ℝ) : StrictMono (eta c) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(eta_deriv c r).deriv]
  exact one_div_pos.mpr (size_pos _ _)

theorem eta_ne (hc : c ≠ 0) (r : ℝ) : eta c r ≠ 0 := by
  have h := Complex.ofReal_ne_zero.mp (rate_ne hc)
  rw [eta,if_neg h]
  exact div_ne_zero (by norm_num) (mul_ne_zero h (size_pos c r).ne')

#print axioms zero_transform
#print axioms moments_zero
#print axioms strict

end Scan

end Window

end ADM.Quantum.HJ.TensorCubic
