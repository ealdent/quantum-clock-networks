import TorusQuadraticHeisenbergBase

/-! # A Wronskian removes both oscillator coefficients -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

namespace Heisenberg

/-- The corresponding component of the inverse fundamental matrix, multiplied by two. -/
def balance (s c : ℝ) (A : Finset Site) (i : Site) (b : Bool) (N : ℕ)
    (x y : Space) (t : ℝ) : ℂ :=
  waveDen (gain s c i) t * lower s c A i b N x y t -
    waveNum (gain s c i) t * conj (lower s c A i (!b) N y x t)

theorem balance_zero (s c : ℝ) (A : Finset Site) (i : Site) (b : Bool)
    (N : ℕ) (x y : Space) :
    balance s c A i b N x y 0 = 2 * lower s c A i b N x y 0 := by
  simp only [balance,Pair.waveDen,Pair.waveNum,Pair.q_zero,Pair.p_zero,Complex.I_mul_I]
  ring

theorem balance_derivative (hk : gain s c i ≠ 0) (A : Finset Site)
    (b : Bool) (N : ℕ) (x y : Space) (t : ℝ) :
    HasDerivAt (balance s c A i b N x y)
      (Complex.I * (waveDen (gain s c i) t * remainder s c A i b N x y t +
        waveNum (gain s c i) t * conj (remainder s c A i (!b) N y x t))) t := by
  refine (((Pair.wave_den_deriv hk t).mul (lower_derivative s c A i b N x y t)).sub
    ((Pair.wave_num_deriv hk t).mul (upper_derivative s c A i b N x y t))).congr_deriv ?_
  ring

theorem waves_bound (hk : k ≠ 0) (a : ℝ) :
    ∃ L > (0:ℝ), ∀ t : ℝ, |t| ≤ a → ‖waveDen k t‖ ≤ L ∧ ‖waveNum k t‖ ≤ L := by
  have hc : Continuous (waveDen k) :=
    continuous_iff_continuousAt.mpr fun t => (Pair.wave_den_deriv hk t).continuousAt
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=-a) (b:=a)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|L|+1,by positivity,fun t ht => ?_⟩
  have h := (hL t (abs_le.mp ht)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨h,(Pair.wave_num_lt_den _ _).le.trans h⟩

theorem balance_bound (hk : gain s c i ≠ 0) (b : Bool) {L : ℝ}
    (hl : ∀ r : ℝ, |r| ≤ a → ‖waveDen (gain s c i) r‖ ≤ L ∧ ‖waveNum (gain s c i) r‖ ≤ L)
    (hr : ∀ r : ℝ, |r| ≤ a → ‖remainder s c A i b N x y r‖ ≤ ε)
    (hr' : ∀ r : ℝ, |r| ≤ a → ‖remainder s c A i (!b) N y x r‖ ≤ ε)
    (ht : |t| ≤ a) :
    ‖balance s c A i b N x y t - 2 * lower s c A i b N x y 0‖ ≤ 2*L*ε*|t| := by
  have h (r : ℝ) (h₁ : r ∈ Icc (-a) a) :
      DifferentiableAt ℝ (balance s c A i b N x y) r ∧
      ‖deriv (balance s c A i b N x y) r‖ ≤ 2*L*ε := by
    have h₂ := abs_le.mpr h₁
    have hd := balance_derivative hk A b N x y r
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv,norm_mul,Complex.norm_I,one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have hL := hl r h₂
    refine (add_le_add (mul_le_mul hL.1 (hr r h₂) (norm_nonneg _) ((norm_nonneg _).trans hL.1))
      (mul_le_mul hL.2 (hr' r h₂) (norm_nonneg _) ((norm_nonneg _).trans hL.2))).trans_eq ?_
    ring
  have h0 : |(0:ℝ)| ≤ a := by rw [abs_zero]; exact (abs_nonneg _).trans ht
  have hm := (convex_Icc (-a) a).norm_image_sub_le_of_norm_deriv_le
    (fun r hr => (h r hr).1) (fun r hr => (h r hr).2) (abs_le.mp h0) (abs_le.mp ht)
  rwa [balance_zero,Real.norm_eq_abs,sub_zero] at hm

private theorem gap (k t : ℝ) : conj (waveDen k t) * waveDen k t -
    waveNum k t * conj (waveNum k t) = 4 := by
  rw [Complex.conj_mul',Complex.mul_conj']
  exact_mod_cast Pair.wave_gap k t

theorem reconstruct (s c : ℝ) (A : Finset Site) (i : Site) (b : Bool)
    (N : ℕ) (x y : Space) (t : ℝ) :
    4 * lower s c A i b N x y t =
      conj (waveDen (gain s c i) t) * balance s c A i b N x y t +
      waveNum (gain s c i) t * conj (balance s c A i (!b) N y x t) := by
  simp only [balance,map_sub,map_mul,starRingEnd_self_apply,Bool.not_not]
  linear_combination -lower s c A i b N x y t * gap (gain s c i) t

#print axioms balance_derivative
#print axioms balance_bound
#print axioms reconstruct
end Heisenberg

end ADM.Quantum.Osgood.Quadratic
