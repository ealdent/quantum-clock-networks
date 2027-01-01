import ModularTime.AreaLawPrimitive
import ModularTime.AreaLawOrder

/-! A certified finite matrix test for the least squared angular price and for every
success multiplier. The polynomial coefficients may be vectors. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Matrix
open scoped ComplexOrder MatrixOrder
variable {m q : ℕ} {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype I] {a r : ℝ} {g : ℝ → ℝ}

theorem angle_coefficient (k : ℤ) :
    coefficient (fun t => t^2) k =
      if k=0 then (π:ℂ)^2/3 else 2*(-1:ℂ)^k/(k:ℂ)^2 := by
  split_ifs with hk
  · subst k
    simp only [coefficient,harmonic_zero,mul_one,integral_complex_ofReal,circle_variance]
    push_cast
    rfl
  have hz : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hf : freq k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hz) Complex.I_ne_zero
  have hs : freq k^2 = -(k:ℂ)^2 := by
    rw [freq,mul_pow,neg_sq,Complex.I_sq]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 3 hf)
  rw [weighted_coefficient,pow_succ,hs]
  field_simp

def energyMatrix (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if i=j then (π:ℂ)^2/3 else 2*(-1:ℂ)^delta i j/(delta i j:ℂ)^2

theorem angular_matrix (q : ℕ) :
    toeplitz q (fun t => t^2) = energyMatrix q := by
  ext i j
  simp only [toeplitz,energyMatrix,angle_coefficient,delta_zero]

theorem history_price (p : Fin q → E) (hn : (∑ i, ‖p i‖^2)=1)
    (ht : (energyMatrix q - (a:ℂ) • 1).PosSemidef) :
    a ≤ ∫ t, t^2*‖series 0 p t‖^2 ∂circle := by
  rw [← angular_matrix] at ht
  simpa only [hn,mul_one] using rayleigh_lower (by fun_prop) ht p

theorem spectral_success (y : I → ℤ) (v : I → Fin m → E)
    (hm : (∑ i, ∑ j, ‖v i j‖^2)=1)
    (hg : Continuous g) (hp : ∀ t, 0 < r+g t)
    (ht : (1 - toeplitz q (fun t => (r+g t)⁻¹)).PosSemidef) :
    hits q y v - (∫ t, g t*‖columns y v t‖^2 ∂circle) ≤ r :=
  success_bound y v hm hg hp (matrix_test (continuous_const.add hg) hp ht)

end ModularTime.Gowdy.HistoryReader.Angles
