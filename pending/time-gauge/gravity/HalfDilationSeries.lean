import HalfDilationWeight
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Finite steps of analytic continuation for oscillatory moments
The exponential tail allows imaginary frequency increments of absolute
value below 1/2. Iteration reaches every real Fourier frequency.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Gowdy.Weyl
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 240000

def freqKernel (h : H) (u : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  phase (u*Real.exp x) * (basis 1 n x:ℂ) * conj (h x)

theorem freq_norm (h : H) (u : ℝ) (n : ℕ) (x : ℝ) :
    ‖freqKernel h u n x‖ = basis 1 n x * ‖h x‖ := by
  rw [freqKernel,norm_mul,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (basis_pos _ _ _),Complex.norm_conj]

theorem freq_meas (h : H) (u : ℝ) (n : ℕ) :
    AEStronglyMeasurable (freqKernel h u n) := by
  have hc : Continuous (fun x => phase (u*Real.exp x) * (basis 1 n x:ℂ)) := by
    unfold phase basis amp
    fun_prop
  exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h).star

theorem freq_int (h : H) (u : ℝ) (n : ℕ) : Integrable (freqKernel h u n) := by
  refine (integrable_norm_iff (freq_meas h u n)).mp ?_
  simp_rw [freq_norm]
  exact (basis_mem zero_lt_one n).integrable_mul (Lp.memLp h).norm

private def coeff (z : ℂ) (k : ℕ) := z^k / (k.factorial:ℂ)

private theorem coeff_sum (z : ℂ) : HasSum (coeff z) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.exp_series_hasSum_exp' z).congr_fun fun k => ?_
  rw [coeff,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem coeff_norm_sum (z : ℂ) :
    HasSum (fun k => ‖coeff z k‖) (Real.exp ‖z‖) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.exp_series_hasSum_exp' ‖z‖).congr_fun fun k => ?_
  rw [coeff,norm_div,norm_pow,Complex.norm_natCast,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem weighted_int (h : H) (u v : ℝ) (n : ℕ) (hv : |v| < 1/2) :
    Integrable (fun x : ℝ =>
      Real.exp ‖(↑(v*Real.exp x):ℂ) * Complex.I‖ * ‖freqKernel h u n x‖) := by
  have hc : 0 < 1 - 2*|v| := by linarith
  refine ((basis_mem hc n).integrable_mul (Lp.memLp h).norm).congr
    (Eventually.of_forall fun x => ?_)
  change basis _ _ x * ‖h x‖ = _
  dsimp only
  rw [freq_norm,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (Real.exp_pos x),← mul_assoc]
  congr 1
  rw [basis,basis,← mul_assoc,amp,amp,← Real.exp_add]
  congr 2
  ring

theorem frequency_series (h : H) (u v : ℝ) (n : ℕ) (hv : |v| < 1/2) :
    HasSum (fun k => coeff ((v:ℂ)*Complex.I) k * ∫ x, freqKernel h u (n+k) x)
      (∫ x, freqKernel h (u+v) n x) := by
  let z := fun x : ℝ => (↑(v*Real.exp x):ℂ) * Complex.I
  let F := fun (k : ℕ) (x : ℝ) => coeff (z x) k * freqKernel h u n x
  have hs (x : ℝ) : HasSum (fun k => ‖F k x‖)
      (Real.exp ‖z x‖ * ‖freqKernel h u n x‖) := by
    simpa only [F,norm_mul] using (coeff_norm_sum (z x)).mul_right ‖freqKernel h u n x‖
  have hh : HasSum (fun k => ∫ x, F k x) (∫ x, freqKernel h (u+v) n x) := by
    refine hasSum_integral_of_dominated_convergence (fun k x => ‖F k x‖) (F:=F) (fun k => ?_)
      (fun _ => Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun x =>
        (hs x).summable) ?_ (Eventually.of_forall fun x => ?_)
    · have hc : Continuous (fun x => coeff (z x) k) := by unfold coeff z; fun_prop
      exact hc.aestronglyMeasurable.mul (freq_meas h u n)
    · simp_rw [fun x => (hs x).tsum_eq]
      exact weighted_int h u v n hv
    · have e : freqKernel h (u+v) n x = Complex.exp (z x) * freqKernel h u n x := by
        rw [freqKernel,freqKernel,add_mul,phase_add]
        change _ = phase (v*Real.exp x) * _
        ring
      rw [e]
      exact (coeff_sum (z x)).mul_right (freqKernel h u n x)
  refine hh.congr_fun fun k => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only [F,z,coeff,freqKernel,basis]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,pow_add]
  ring

#print axioms freq_int
#print axioms frequency_series
end ADM.Quantum.HalfFock.Dilation
