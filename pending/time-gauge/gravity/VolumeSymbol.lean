import VolumeCauchy
import HJMiniReduction

/-! # From the fixed-volume ADM restriction to the oscillator constraint

M multiplies the original action. The canonical tensor coordinate x
is √M times the dimensionless metric amplitude. Setting M=1 retains
all the normalizations of the fixed-volume restriction.
-/
noncomputable section
namespace ADM.Cone.Volume
open Quantum.HJ.Mini
set_option maxHeartbeats 900000

def speed (M : ℝ) := Real.sqrt (8*M/3)
def coupling (M k : ℝ) := 2*M*k^2/3

def symbol (v κ q V P x p : ℝ) := -P^2 + A v V * p^2 + L κ q (V,x)

theorem speed_pos {M : ℝ} (hm : 0 < M) : 0 < speed M := by
  unfold speed
  positivity

theorem speed_sq {M : ℝ} (hm : 0 < M) : speed M ^ 2 = 8*M/3 :=
  Real.sq_sqrt (by positivity)

theorem coupling_nonneg {M : ℝ} (hm : 0 < M) (k : ℝ) : 0 ≤ coupling M k := by
  unfold coupling
  positivity

theorem area_scale (α : ℝ) : inverseArea (Real.exp α ^ 3) = (Real.exp α ^ 2)⁻¹ := by
  rw [inverseArea, Real.log_pow, Real.log_exp]
  norm_num
  rw [show -(2 * (3 * α)) / 3 = -(α+α) by ring, Real.exp_neg, Real.exp_add, sq]

theorem scaled_canonical {M : ℝ} (hm : 0 < M) (α P p dV dx : ℝ) :
    M * (3 * (Real.exp α)^3 * P / M * (dV / (3 * (Real.exp α)^3)) +
      (p / Real.sqrt M) * (dx / Real.sqrt M)) = P*dV + p*dx := by
  have hs := Real.sqrt_pos.mpr hm
  have he := Real.exp_pos α
  field_simp
  rw [Real.sq_sqrt hm.le]
  ring

theorem scaled_constraint {M c Λ : ℝ} (hm : 0 < M) (hc : c^2 = 16*Λ/3)
    (α P : ℝ) (k : ℕ) (x p : ℝ) :
    (8 * M / (3 * (Real.exp α)^3)) *
      (M * constraint Λ α (3 * (Real.exp α)^3 * P / M) k
        (x / Real.sqrt M) (p / Real.sqrt M)) =
    symbol (speed M) (M*c) (coupling M k) (Real.exp α ^ 3) P x p := by
  simp only [constraint, baseEnergy, symbol, A, speed_sq hm, L, area_scale, coupling,
    div_pow, mul_pow, Real.sq_sqrt hm.le, hc]
  have he := Real.exp_pos α
  field_simp
  ring

theorem physical_tensor {M : ℝ} (hm : 0 < M) (c : ℝ) (k : ℕ)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) :
    ∃ Ψ, Physical (speed M) (M*c) (coupling M k) Ψ ∧ Starts (M*c) g Ψ ∧
      ∀ Φ, Physical (speed M) (M*c) (coupling M k) Φ → Starts (M*c) g Φ → Set.EqOn Φ Ψ positive :=
  volume_cauchy (speed_pos hm).ne' _ _ hg

#print axioms speed_pos
#print axioms coupling_nonneg
#print axioms area_scale
#print axioms scaled_canonical
#print axioms scaled_constraint
#print axioms physical_tensor
end ADM.Cone.Volume
