import GraphKinematicsReal

/-! # Reflections in real forms, and their unitary product -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

open scoped ComplexConjugate
namespace RealForm
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Mirror (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  K : E ≃ₗᵢ[ℝ] E
  invol : ∀ x, K (K x) = x
  twist : ∀ x, K (Complex.I • x) = -(Complex.I • K x)

local instance targetReal : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

theorem imaginary (x y : E) : (⟪x,y⟫_ℂ).im = ⟪Complex.I • x,y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ,inner_smul_left,Complex.conj_I]
  change _ = (-Complex.I * _).re
  rw [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]

theorem conjugation [CompleteSpace E] {R : Set E} (h : Compatible R) :
    ∃ k : Mirror E, ∀ x ∈ R, k.K x = x := by
  obtain ⟨L,hs,hc,hL⟩ := real_subspace h
  letI : CompleteSpace L := hc.completeSpace_coe
  have ho (x : E) : x ∈ L ↔ Complex.I • x ∈ Lᗮ := by
    rw [hL,L.mem_orthogonal]
    simp_rw [imaginary,real_inner_comm (Complex.I • x)]
  have hi (x : E) (hx : x ∈ Lᗮ) : Complex.I • x ∈ L := by
    rw [ho,smul_smul,Complex.I_mul_I,neg_one_smul]
    exact Lᗮ.neg_mem hx
  have hr (x : E) : L.reflection (Complex.I • x) = -(Complex.I • L.reflection x) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K:=L) x
    rw [smul_add,map_add,map_add,Submodule.reflection_mem_subspace_eq_self ha,
      Submodule.reflection_mem_subspace_eq_self (hi b hb),
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hb,
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ((ho a).mp ha),
      smul_add,smul_neg]
    abel
  exact ⟨⟨L.reflection,L.reflection_reflection,hr⟩,
    fun _ hu => Submodule.reflection_mem_subspace_eq_self (hs hu)⟩

namespace Mirror
variable (k r : Mirror E)

theorem inner (x y : E) : ⟪k.K x,k.K y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
  apply Complex.ext
  · rw [Complex.conj_re]
    exact ((real_inner_eq_re_inner ℂ (k.K x) (k.K y)).symm.trans
      (k.K.inner_map_map x y)).trans (real_inner_eq_re_inner ℂ x y)
  · rw [Complex.conj_im,imaginary,imaginary,
      show Complex.I • k.K x = -k.K (Complex.I • x) by rw [k.twist,neg_neg],
      inner_neg_left,k.K.inner_map_map]

theorem complex_linear (c : ℂ) (x : E) :
    k.K (r.K (c • x)) = c • k.K (r.K x) := by
  have hd (y : E) : c • y = c.re • y + c.im • (Complex.I • y) := by
    rw [←Complex.coe_smul,←Complex.coe_smul,←mul_smul,←add_smul,Complex.re_add_im]
  rw [hd,hd (k.K _),map_add,map_smul,map_smul,r.twist,map_add,map_smul,map_smul,
    map_neg,k.twist,neg_neg]

def unitary : E ≃ₗᵢ[ℂ] E :=
  { toEquiv := r.K.toEquiv.trans k.K.toEquiv
    map_add' := fun x y => by simp
    map_smul' := fun c x => k.complex_linear r c x
    norm_map' := fun x => by simp }

end Mirror
end RealForm
#print axioms RealForm.conjugation
#print axioms RealForm.Mirror.unitary
end ADM.GraphKinematics
