import GowdyBackFourier
import GowdyCrossVolumeMovingBase

/-! # Polarized radiation on finite real Fourier data in the volume chart -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Scale
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Back Cross.VolumeMovingForm
open scoped Interval
variable {α : Type} [Fintype α]

/-- The Fourier coordinate map uses dx, with circumference 2π. Its
coefficient momentum is therefore paired with no extra 2π factor. -/
theorem symplectic (K : Cutoff α) (p dq : Index α → ℝ) :
    (∫ x in (0:ℝ)..Back.period, K.frame.series p x * K.frame.series dq x) =
      ∑ i, p i * dq i :=
  K.frame.product_integral LinearMap.id p dq

theorem spatial_derivative (K : Cutoff α) (q : Index α → ℝ) (x : ℝ) :
    HasDerivAt (K.frame.series q) (K.frame.series (K.frame.rotate q) x) x := by
  rw [Back.Frame.rotate_eq]
  unfold Back.Frame.series
  simp only [smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ => ?_
  unfold Back.Frame.basis
  rw [← K.frame.gradient]
  unfold harmonic
  convert (((((hasDerivAt_id' x).const_mul (K.frame.freq i:ℝ)).add_const
    (K.frame.phase i)).cos.const_mul (K.frame.scale i)).mul_const (q i)) using 1
  ring

theorem gradient_sum (K : Cutoff α) (q : Index α → ℝ) :
    (∫ x in (0:ℝ)..Back.period, (deriv (K.frame.series q) x)^2) =
      ∑ i, (K.freq i : ℝ)^2 * (q i)^2 := by
  simp only [fun x => (spatial_derivative K q x).deriv,sq]
  rw [symplectic,← Equiv.sum_comp K.frame.partner]
  apply Finset.sum_congr rfl
  intro i _
  rw [Back.Frame.rotate,K.frame.flip,smul_eq_mul]
  rcases i with _|⟨j,d⟩
  · simp [Cutoff.frame,Cutoff.weight,Cutoff.freq]
  cases d <;> simp [Cutoff.frame,Cutoff.weight,Cutoff.freq] <;> ring

def oneMode (k b : ℝ) (ν : ℕ) (q p : ℝ) :=
  2 * π / k * (p^2 + exp b ^ 2 * (ν:ℝ)^2 * q^2)

theorem polarization (K : Cutoff α) (q p : Index α → ℝ) (k b : ℝ) :
    2*π/k * (∫ x in (0:ℝ)..Back.period, kinetic (K.frame.series q x) (K.frame.series p x) 0 +
      exp b ^ 2 * gradient (K.frame.series q x) (deriv (K.frame.series q) x) 0) =
      ∑ i, oneMode k b (K.freq i) (q i) (p i) := by
  simp only [kinetic,gradient,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,add_zero]
  have hc (v : Index α → ℝ) : Continuous (fun x => K.frame.series v x ^ 2) := by
    simp only [sq]
    exact K.frame.product_cont (LinearMap.id : ℝ →ₗ[ℝ] ℝ) v v
  have hg : Continuous (fun x => exp b ^ 2 * deriv (K.frame.series q) x ^ 2) := by
    simp only [fun x => (spatial_derivative K q x).deriv]
    exact continuous_const.mul (hc _)
  have hq : (∫ x in (0:ℝ)..Back.period, K.frame.series p x ^ 2) = ∑ i, (p i)^2 := by
    simp only [sq]; exact symplectic _ _ _
  rw [intervalIntegral.integral_add ((hc p).intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,gradient_sum,hq,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold oneMode; ring

#print axioms symplectic
#print axioms spatial_derivative
#print axioms gradient_sum
#print axioms oneMode
#print axioms polarization

end ADM.Gowdy.VolumeUV.Scale
