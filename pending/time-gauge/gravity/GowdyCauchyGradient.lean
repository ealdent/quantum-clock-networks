import GowdyCauchyRough
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Gradient energy of classical approximations to rough observations

Mode-by-mode convergence is sufficient. A uniform bound on the spatial
gradient would force finite total power of the limiting coefficients.
The zero mode and canonical momenta are unrestricted.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set MeasureTheory Real Filter Finset
open scoped Topology
set_option maxHeartbeats 860000

def quadrature (θ : UV.Tower) (n : ℕ) := θ n - π/2

theorem test_continuous (θ : UV.Tower) (n : ℕ) : Continuous (test θ n) := by
  unfold test Back.harmonic
  fun_prop

theorem test_periodic (θ : UV.Tower) (n : ℕ) : test θ n (2*π) = test θ n 0 := by
  unfold test Back.harmonic
  rw [add_comm _ (θ n), Real.cos_add_nat_mul_two_pi,mul_zero,zero_add]

theorem test_quadrature (θ : UV.Tower) (n : ℕ) (x : ℝ) :
    HasDerivAt (test (quadrature θ) n) (UV.freq n * test θ n x) x := by
  have e : test (quadrature θ) n = fun y => (√π)⁻¹ * sin (UV.freq n * y + θ n) := by
    funext y
    simp only [test,Back.harmonic,quadrature,Nat.cast_add,Nat.cast_one,← add_sub_assoc,
      cos_sub_pi_div_two,UV.freq]
  rw [e]
  convert ((((hasDerivAt_id' x).const_mul (UV.freq n)).add_const (θ n)).sin.const_mul (√π)⁻¹)
    using 1
  simp only [test,Back.harmonic,Nat.cast_add,Nat.cast_one,UV.freq]
  ring

variable {d : Data}

theorem fourier_derivative (h : d.Circle) (θ : UV.Tower) (n : ℕ) :
    fourier (quadrature θ) (deriv d.g) n = -(UV.freq n * fourier θ d.g n) := by
  have hc := d.g2.continuous
  have hd := d.g2.continuous_deriv (by norm_num)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 2*π) (u' := fun x => UV.freq n * test θ n x) (v' := deriv d.g)
    (test_continuous (quadrature θ) n).continuousOn hc.continuousOn
    (fun x _ => test_quadrature θ n x)
    (fun x _ => (d.g2.differentiable (by norm_num) x).hasDerivAt)
    ((continuous_const.mul (test_continuous θ n)).intervalIntegrable _ _)
    (hd.intervalIntegrable _ _)
  have ep : d.g (2*π) = d.g 0 := by simpa using h.1 0
  rw [test_periodic,ep,sub_self,zero_sub] at he
  unfold fourier
  rw [he,← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

theorem bessel_bound {f : ℝ → ℝ} (hf : SpatialL2 f) (θ : UV.Tower) (N : ℕ) :
    (∑ n ∈ range N, fourier θ f n ^ 2) ≤ ∫ x in 0..2*π, f x ^ 2 := by
  change MemLp f 2 spatialMeasure at hf
  have h := (test_orthonormal θ).sum_inner_products_le (hf.toLp f) (s := range N)
  rw [← real_inner_self_eq_norm_sq,spatial_inner] at h
  simpa only [testLp,spatial_inner,Real.norm_eq_abs,sq_abs,fourier,← sq] using h

def gradientPower (d : Data) := ∫ x in 0..2*π, deriv d.g x ^ 2

theorem gradient_bound (h : d.Circle) (θ : UV.Tower) (N : ℕ) :
    (∑ n ∈ range N, fourier θ d.g n ^ 2) ≤ gradientPower d := by
  refine le_trans ?_ (bessel_bound (continuous_L2 (d.g2.continuous_deriv (by norm_num)))
    (quadrature θ) N)
  apply sum_le_sum
  intro n _
  rw [fourier_derivative h,neg_sq,mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (UV.freq_ge n))

def partialPower (z : UV.Paired) (N : ℕ) := ∑ n ∈ range N, (z.1 n ^ 2 + z.2 n ^ 2)

theorem partial_bound (h : d.Circle) (N : ℕ) :
    partialPower (coordinates d.g) N ≤ 2 * gradientPower d := by
  rw [partialPower,sum_add_distrib,two_mul]
  exact add_le_add (gradient_bound h (fun _ => 0) N) (gradient_bound h (fun _ => -(π/2)) N)

def Approximates (D : ℕ → Data) (z : UV.Paired) : Prop :=
  ∀ n : ℕ, Tendsto (fun j => (coordinates (D j).g).1 n) atTop (𝓝 (z.1 n)) ∧
    Tendsto (fun j => (coordinates (D j).g).2 n) atTop (𝓝 (z.2 n))

theorem Approximates.partial {D : ℕ → Data} {z : UV.Paired} (h : Approximates D z) (N : ℕ) :
    Tendsto (fun j => partialPower (coordinates (D j).g) N) atTop (𝓝 (partialPower z N)) :=
  tendsto_finset_sum _ (fun n _ => ((h n).1.pow 2).add ((h n).2.pow 2))

theorem gradient_diverges {D : ℕ → Data} {z : UV.Paired} (hp : ∀ j, (D j).Circle)
    (h : Approximates D z) (hz : ¬ finitePower z) :
    Tendsto (fun j => gradientPower (D j)) atTop atTop := by
  have hinf : Tendsto (partialPower z) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)).mp hz
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨N,hN⟩ := (hinf.eventually (eventually_gt_atTop (2*b))).exists
  filter_upwards [(h.partial N).eventually (lt_mem_nhds hN)] with j hj
  have ht := partial_bound (hp j) N
  change 2*b < partialPower (coordinates (D j).g) N at hj
  linarith

#print axioms test_continuous
#print axioms test_periodic
#print axioms test_quadrature
#print axioms fourier_derivative
#print axioms bessel_bound
#print axioms gradient_bound
#print axioms partial_bound
#print axioms Approximates.partial
#print axioms gradient_diverges
end ADM.Gowdy.Cauchy
