import ShearDiagonal
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # A smooth periodic shear with prescribed sparse Fourier response -/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace Wheeler HJ Filter MeasureTheory
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

variable (K : Frequencies)

def wave (j : ℕ) (x : ℝ) : ℝ :=
  -(((K.seq j : ℝ)^(2*(j+1)+1))⁻¹) * Real.cos ((K.seq j:ℝ)*x)

def signal (j : ℕ) (x : ℝ) : ℝ :=
  (gain j (K.seq j))⁻¹ * Real.sin ((K.seq j:ℝ)*x)

theorem wave_smooth (j : ℕ) : ContDiff ℝ ∞ (wave K j) :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).cos

theorem wave_deriv (j : ℕ) (x : ℝ) : deriv (wave K j) x = signal K j x := by
  have hd := (((hasDerivAt_id' x).const_mul (K.seq j : ℝ)).cos).const_mul
    (-((K.seq j : ℝ)^(2*(j+1)+1))⁻¹)
  have hn : (K.seq j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (K.pos j).ne'
  unfold wave signal gain
  rw [hd.deriv,pow_succ]
  field_simp

theorem geometric : Summable (fun n : ℕ => (2:ℝ)⁻¹ ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem inverse_bound (j k : ℕ) (hk : k+j ≤ 2*(j+1)+1) :
    ((K.seq j : ℝ)^(2*(j+1)+1))⁻¹ * (K.seq j : ℝ)^k ≤ (2:ℝ)⁻¹ ^ j := by
  have hn : 2 ≤ (K.seq j : ℝ) := by exact_mod_cast K.first j
  have hp : 0 < (K.seq j : ℝ) := by linarith
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn j)
    (by positivity)) ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) hk

theorem wave_bound (j k : ℕ) (hk : k+j ≤ 2*(j+1)+1) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (wave K j) x‖ ≤ (2:ℝ)⁻¹ ^ j := by
  have d : ContDiff ℝ k (fun z : ℝ => Real.cos ((K.seq j:ℝ)*z)) :=
    (contDiff_const.mul contDiff_id).cos
  unfold wave
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul d.contDiffAt,
    iteratedDeriv_comp_const_mul Real.contDiff_cos,Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((K.seq j : ℝ)^(2*(j+1)+1))⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ (K.seq j : ℝ)^k)]
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.abs_iteratedDeriv_cos_le_one _ _)).trans (inverse_bound K j k hk)

theorem wave_sum (x : ℝ) : Summable (fun j => wave K j x) := by
  refine geometric.of_norm_bounded fun j => ?_
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero] using
    wave_bound K j 0 (by omega) x

theorem deriv_bound (j : ℕ) (x : ℝ) : ‖deriv (wave K j) x‖ ≤ (2:ℝ)⁻¹ ^ j := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one] using
    wave_bound K j 1 (by omega) x

def sparse : Profile where
  g x := ∑' j, wave K j x
  smooth := by
    refine contDiff_tsum_of_eventually (v:=fun _ j => (2:ℝ)⁻¹ ^ j)
      (wave_smooth K) (fun _ _ => geometric) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k] with j hj
    exact wave_bound K j k (by omega)
  periodic := by
    intro x
    refine tsum_congr fun j => ?_
    simp only [wave,mul_add,Real.cos_add_nat_mul_two_pi]

theorem signal_bound (j : ℕ) (x : ℝ) : ‖signal K j x‖ ≤ (2:ℝ)⁻¹ ^ j := by
  rw [← wave_deriv]
  exact deriv_bound K j x

theorem slope_sum (x : Point) :
    eval x (slope (sparse K)) = ∑' j, signal K j (x 0) := by
  rw [slope_eval]
  change deriv (fun y => ∑' j, wave K j y) _ = _
  rw [deriv_tsum geometric (fun j => (wave_smooth K j).differentiable (by simp))
    (deriv_bound K) (wave_sum K 0)]
  exact tsum_congr fun j => wave_deriv K j _

#print axioms wave_deriv
#print axioms wave_bound
#print axioms signal_bound
#print axioms slope_sum
end ADM.Quantum.Shear
