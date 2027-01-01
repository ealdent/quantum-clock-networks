import DensityCov
import Mathlib.Analysis.Complex.Basic

/-! # Complex transition amplitudes on real density tests

For the full complex Ward identity the imaginary part of every
transition pairing must vanish, since it is itself an invariant real
bilinear form whose value at (1,1) is zero.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance realSpace : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

def ComplexInvariant (w : ℝ) (j : R →ₗ[ℝ] E) : Prop := ∀ (i : Fin 3) (h f g : R),
  ⟪j (ρ w i h f),j g⟫_ℂ + ⟪j f,j (ρ w i h g)⟫_ℂ = 0

variable {w : ℝ} {j : R →ₗ[ℝ] E}

theorem ComplexInvariant.real (H : ComplexInvariant w j) : Invariant w j := by
  intro i a f g
  exact congrArg Complex.re (H i a f g)

private def imaginary (j : R →ₗ[ℝ] E) : Form :=
  LinearMap.mk₂ ℝ (fun f g => (⟪j f,j g⟫_ℂ).im)
    (by intros; simp only [map_add,inner_add_left,Complex.add_im])
    (by
      intro r f g
      change (⟪j (r • f),j g⟫_ℂ).im = _
      rw [map_smul]
      change (⟪(r:ℂ) • j f,j g⟫_ℂ).im = _
      rw [inner_smul_left,Complex.conj_ofReal,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero]
      rfl)
    (by intros; simp only [map_add,inner_add_right,Complex.add_im])
    (by
      intro r f g
      change (⟪j f,j (r • g)⟫_ℂ).im = _
      rw [map_smul]
      change (⟪j f,(r:ℂ) • j g⟫_ℂ).im = _
      rw [inner_smul_right,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero]
      rfl)

theorem ComplexInvariant.imag_zero (H : ComplexInvariant w j) (f g : R) :
    (⟪j f,j g⟫_ℂ).im = 0 := by
  have h : Ward w (imaginary j) := fun i a r s => congrArg Complex.im (H i a r s)
  have u : imaginary j 1 1 = 0 := by
    change (⟪j 1,j 1⟫_ℂ).im = 0
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖j 1‖ : ℂ)^2).im = 0
    rw [← Complex.ofReal_pow,Complex.ofReal_im]
  change imaginary j f g = 0
  rcases ward_iff.mp h with hz | ⟨_,hh⟩ | ⟨_,ho⟩
  · rw [hz]; rfl
  · rw [hh,u,zero_mul]
  · rw [ho,u,zero_mul,zero_mul]

theorem complex_iff : ComplexInvariant w j ↔
    Invariant w j ∧ ∀ f g, (⟪j f,j g⟫_ℂ).im = 0 := by
  refine ⟨fun h => ⟨h.real,h.imag_zero⟩,?_⟩
  rintro ⟨hr,hi⟩ i a f g
  apply Complex.ext
  · exact hr i a f g
  · rw [Complex.add_im,hi,hi,zero_add,Complex.zero_im]

theorem ComplexInvariant.half (H : ComplexInvariant (1/2) j) (f g : R) :
    ⟪j f,j g⟫_ℂ = ((‖j 1‖^2 * avg (f*g):ℝ):ℂ) := by
  apply Complex.ext
  · exact H.real.half f g
  · exact H.imag_zero f g

theorem ComplexInvariant.one (H : ComplexInvariant 1 j) (f : R) :
    j f = avg f • j 1 := H.real.one f

theorem ComplexInvariant.zero (H : ComplexInvariant w j) (hh : w ≠ 1/2) (ho : w ≠ 1) :
    j = 0 := H.real.zero hh ho

#print axioms ComplexInvariant.imag_zero
#print axioms complex_iff
#print axioms ComplexInvariant.half
#print axioms ComplexInvariant.one
#print axioms ComplexInvariant.zero
end ADM.Quantum.DensityCov
