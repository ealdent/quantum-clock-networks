import GowdyBackFrame

/-! # Noncommutative Fourier products

Cross-frequency cancellation needs no commutation assumptions. The order
of the two coefficients in every summand is the original product order.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000
variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A]

namespace Frame
variable (B : Frame ι)

def basis (i : ι) := harmonic (B.freq i) (B.phase i) (B.scale i)

def series (q : ι → A) (x : ℝ) := ∑ i, B.basis i x • q i

def rotate (q : ι → A) (i : ι) := B.weight (B.partner i) • q (B.partner i)

theorem rotate_eq (q : ι → A) (x : ℝ) :
    B.series (B.rotate q) x = ∑ i, (B.weight i * B.basis (B.partner i) x) • q i := by
  rw [series,← Equiv.sum_comp B.partner]
  simp only [rotate,B.flip,smul_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

omit [Fintype ι] in
theorem basis_cont (i : ι) : Continuous (B.basis i) := by unfold basis harmonic; fun_prop

theorem series_prod (q r : ι → A) (x : ℝ) :
    B.series q x * B.series r x =
      ∑ i, ∑ j, (B.basis i x * B.basis j x) • (q i * r j) := by
  rw [series,series,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem product_cont (L : A →ₗ[ℝ] ℝ) (q r : ι → A) :
    Continuous (fun x => L (B.series q x * B.series r x)) := by
  simp only [series_prod,map_sum,map_smul,smul_eq_mul]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((B.basis_cont i).mul (B.basis_cont j)).mul continuous_const

theorem product_integral (L : A →ₗ[ℝ] ℝ) (q r : ι → A) :
    (∫ x in (0:ℝ)..period, L (B.series q x * B.series r x)) = L (∑ i, q i * r i) := by
  classical
  simp only [series_prod]
  rw [integrate_double L (fun i j x => B.basis i x * B.basis j x) (fun i j => q i * r j)
    (fun i j => (B.basis_cont i).mul (B.basis_cont j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [basis,B.unit,one_smul]
  · intro j _ hji
    unfold basis
    rw [B.orth i j hji.symm,zero_smul]
  · simp

theorem sum_integral (L : A →ₗ[ℝ] ℝ) (q r a b : ι → A) (d : ℝ) :
    (∫ x in (0:ℝ)..period, L (d • (B.series q x * B.series r x + B.series a x * B.series b x))) =
      L (d • ((∑ i, q i * r i) + ∑ i, a i * b i)) := by
  simp only [map_smul,smul_eq_mul,map_add]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((B.product_cont L q r).intervalIntegrable _ _)
      ((B.product_cont L a b).intervalIntegrable _ _), B.product_integral, B.product_integral]

/-- Skewness still holds for ordered products. -/
theorem by_parts (q r : ι → A) :
    (∑ i, B.rotate q i * r i) = -(∑ i, q i * B.rotate r i) := by
  rw [← Equiv.sum_comp B.partner,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rotate,rotate,B.flip,B.skew,smul_mul_assoc,mul_smul_comm,neg_smul,neg_neg]

#print axioms product_integral
#print axioms sum_integral
#print axioms by_parts
end Frame
end ADM.Gowdy.Back
