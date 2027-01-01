import GravOrderedEmpirical

/-! Quantitative diagonalization of Gaussian averaging on every variance monomial. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open TorusSpace (R avg)
open Polynomial HalfFock HalfFock.Moments HalfFock.Variance
open scoped NNReal
open Filter Topology
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000


def empirical (n : ℕ) : P := (((n:ℂ)+1)⁻¹) • squares (n+1)

def reading (n : ℕ) (h : R) : ℝ≥0 :=
  ⟨((n:ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), avg (axis i * h) ^ 2, by positivity⟩

theorem empirical_at (n : ℕ) (h : R) :
    (empirical n).val h = ((reading n h : ℝ):ℂ) := by
  simp [empirical,squares,reading,Finset.sum_apply,B]

def coeff (n : ℕ) : ℕ → ℂ
  | 0 => 1
  | m+1 => (1 + 2*(m:ℂ)*((n:ℂ)+1)⁻¹) * coeff n m

theorem coeff_limit (m : ℕ) : Tendsto (fun n => coeff n m) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => ((n:ℂ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def,one_div] using
      (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
  induction m with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    simpa [coeff] using ((tendsto_const_nhds (x := (1:ℂ))).add
      (hr.const_mul (2*(m:ℂ)))).mul ih

theorem empirical_pow (n m : ℕ) :
    poly (empirical n ^ m) = coeff n m • (X ^ m) := by
  induction m with
  | zero => rw [pow_zero,poly_one,pow_zero,coeff,one_smul]
  | succ m ih =>
    have h : poly (empirical n ^ (m+1)) =
        (1+2*(m:ℂ)*((n:ℂ)+1)⁻¹) • (X * poly (empirical n ^ m)) := by
      rw [empirical,smul_pow,smul_pow,map_smul,map_smul,squares_step,
        mul_smul_comm,smul_smul,smul_smul,Nat.cast_succ]
      congr 1
      have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
      rw [pow_succ]
      field_simp
    rw [h,ih,mul_smul_comm,smul_smul,coeff,← pow_succ']

#print axioms empirical_at
#print axioms coeff_limit
#print axioms empirical_pow
end ADM.Quantum.GravStationary.Ordered
