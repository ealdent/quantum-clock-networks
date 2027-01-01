import GowdyVolumeUVModeAdjoint
import GowdyVolumeUVModeGlobal

/-! # Exact finite products of balanced opposite-frequency evolutions

For every finite harmonic set, single Jacobi solutions solve the sum
of the two-real-mode Hamiltonians and satisfy the common translation
constraint. The derivative here is the derivative of each coefficient. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open Complex (I)
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem slice_product {n : ℕ} {S : Finset ℕ} (hn : n ∈ S) (x : ℕ → Series)
    (p : Configuration) :
    slice n (fun q => ∏ i ∈ S, x i (q i)) p =
      (∏ i ∈ S.erase n, x i (p i)) • x n := by
  funext t
  rw [slice,Pi.smul_apply,smul_eq_mul,← Finset.prod_erase_mul _ _ hn,Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- Finite Leibniz rule for any product of coefficients evolving
under the single-harmonic operators. -/
theorem product_evolves (S : Finset ℕ) (k b : ℝ) {x : ℕ → ℝ → Series}
    (h : ∀ n ∈ S, ∀ q, HasDerivAt (fun t => x n t q) (((-I) • H k n b) (x n b) q) b)
    (p : Configuration) :
    HasDerivAt (fun t => ∏ n ∈ S, x n t (p n))
      (-I * totalH S k b (fun q => ∏ n ∈ S, x n b (q n)) p) b := by
  have hp := HasDerivAt.fun_finset_prod (f := fun n t => x n t (p n))
    (f' := fun n => ((-I) • H k n b) (x n b) (p n))
    (u := S) (fun n hn => h n hn (p n))
  refine hp.congr_deriv ?_
  rw [totalH,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  dsimp only
  rw [slice_product hn (fun i => x i b) p,map_smul,LinearMap.smul_apply,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- Common translation invariance of the diagonal products, including
when only a subset of the harmonics has nonzero occupation. -/
theorem diagonal_product (S : Finset ℕ) (c : ℕ → ℕ → ℂ) :
    let x : Coefficients := fun p => ∏ n ∈ S, diagonal (c n) (p n)
    totalCharge S x = 0 ∧ ∀ θ, translate S θ x = x :=
  ⟨(balanced_diagonal_product S c).totalCharge_eq,
    (balanced_diagonal_product S c).translate_eq⟩

#print axioms slice_product
#print axioms product_evolves
#print axioms diagonal_product

end ADM.Gowdy.VolumeUV.Mode
