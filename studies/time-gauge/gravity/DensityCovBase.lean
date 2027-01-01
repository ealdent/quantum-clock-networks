import PeriodicSpace
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Infinitesimal covariance of density transition kernels

The smearing argument is a smooth real function on the periodic cover.
Only real linearity of the transition map is imposed.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace
open scoped InnerProductSpace

def ρ (w : ℝ) (i : Fin 3) (h f : R) : R :=
  h * chart.d i f + w • (chart.d i h * f)

abbrev Form := R →ₗ[ℝ] R →ₗ[ℝ] ℝ

/-- Algebraic covariance. Symmetry, positivity and continuity are not required. -/
def Ward (w : ℝ) (B : Form) : Prop := ∀ (i : Fin 3) (h f g : R),
  B (ρ w i h f) g + B f (ρ w i h g) = 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Invariant (w : ℝ) (j : R →ₗ[ℝ] E) : Prop := ∀ (i : Fin 3) (h f g : R),
  ⟪j (ρ w i h f),j g⟫_ℝ + ⟪j f,j (ρ w i h g)⟫_ℝ = 0

def kernel (j : R →ₗ[ℝ] E) : Form :=
  LinearMap.mk₂ ℝ (fun f g => ⟪j f,j g⟫_ℝ)
    (by intros; simp only [map_add,inner_add_left])
    (by intros; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
    (by intros; simp only [map_add,inner_add_right])
    (by intros; simp only [map_smul,real_inner_smul_right,smul_eq_mul])

theorem kernel_apply (j : R →ₗ[ℝ] E) (f g : R) :
    kernel j f g = ⟪j f,j g⟫_ℝ := rfl

theorem Invariant.ward {w : ℝ} {j : R →ₗ[ℝ] E} (h : Invariant w j) :
    Ward w (kernel j) := h

#print axioms kernel_apply
#print axioms Invariant.ward
end ADM.Quantum.DensityCov
