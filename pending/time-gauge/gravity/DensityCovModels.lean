import DensityCov
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # Realizations of both exceptional weights

Use a fresh copy of the smooth functions for the mean-square norm,
leaving the existing topology of the torus algebra unchanged.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace UniformSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 900000

theorem mean_invariant : Invariant 1 avg :=
  invariant_one 1 (fun f => (mul_one (avg f)).symm)

theorem mean_nonzero : avg ≠ 0 := by
  intro e
  have h := avg_one
  rw [e,LinearMap.zero_apply] at h
  exact zero_ne_one h

namespace Half

def Test := R

instance testGroup : AddCommGroup Test := inferInstanceAs (AddCommGroup R)
instance testModule : Module ℝ Test := inferInstanceAs (Module ℝ R)

def read : Test →ₗ[ℝ] R where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def write : R →ₗ[ℝ] Test where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem nonnegative (f : R) : 0 ≤ avg (f*f) := by
  by_cases he : f = 0
  · rw [he,zero_mul,map_zero]
  obtain ⟨x,hx⟩ : ∃ x, eval x f ≠ 0 := by
    by_contra! hz
    exact he (eval_ext fun x => (hz x).trans (map_zero _).symm)
  exact (avg_pos_of_point _ (fun y => by rw [map_mul]; exact mul_self_nonneg _)
    x (by rw [map_mul]; exact mul_self_pos.mpr hx)).le

private def core : InnerProductSpace.Core ℝ Test where
  inner f g := avg (read f * read g)
  conj_inner_symm f g := by simp [mul_comm]
  re_inner_nonneg f := nonnegative (read f)
  add_left f g h := by rw [map_add,add_mul,map_add]
  smul_left f g c := by rw [map_smul,smul_mul_assoc,map_smul,smul_eq_mul]; rfl
  definite f h := avg_square (read f) h

instance testNorm : NormedAddCommGroup Test :=
  letI := core
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance testInner : InnerProductSpace ℝ Test := InnerProductSpace.ofCore core

theorem inner_test (x y : Test) : ⟪x,y⟫_ℝ = avg (read x * read y) := rfl

abbrev Space := Completion Test

def includeTest : Test →ₗᵢ[ℝ] Space := Completion.toComplₗᵢ

def embed : R →ₗ[ℝ] Space := includeTest.toLinearMap.comp write

theorem embed_inner (f g : R) : ⟪embed f,embed g⟫_ℝ = avg (f*g) := by
  change ⟪((write f : Test) : Space),((write g : Test) : Space)⟫_ℝ = _
  rw [Completion.inner_coe]
  rfl

theorem embed_dense : DenseRange embed := by
  have hr : Set.range embed = Set.range includeTest := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨write x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨read x,rfl⟩
  intro p
  rw [hr]
  exact Completion.denseRange_coe p

theorem embed_invariant : Invariant (1/2) embed :=
  invariant_half (c := 1) fun f g => by rw [one_mul,embed_inner]

theorem embed_nonzero : embed ≠ 0 := by
  intro he
  have h := embed_inner 1 1
  rw [he,LinearMap.zero_apply,inner_zero_left,one_mul,avg_one] at h
  exact zero_ne_one h

theorem embed_injective : Function.Injective embed :=
  embed_invariant.half_injective embed_nonzero

end Half

/-- Exactly the two exceptional weights allow a nonzero transition map
with values in a complete real inner product space. -/
theorem nonzero_iff (w : ℝ) :
    (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (j : R →ₗ[ℝ] E), Invariant w j ∧ j ≠ 0) ↔
      w = 1/2 ∨ w = 1 := by
  constructor
  · rintro ⟨E,hE,hi,hc,j,h,hne⟩
    by_contra! hbad
    exact hne (h.zero hbad.1 hbad.2)
  · rintro (rfl|rfl)
    · exact ⟨Half.Space,inferInstance,inferInstance,inferInstance,Half.embed,
        Half.embed_invariant,Half.embed_nonzero⟩
    · exact ⟨ℝ,inferInstance,inferInstance,inferInstance,avg,mean_invariant,mean_nonzero⟩

#print axioms mean_invariant
#print axioms Half.inner_test
#print axioms Half.embed_inner
#print axioms Half.embed_dense
#print axioms Half.embed_invariant
#print axioms Half.embed_injective
#print axioms nonzero_iff
end ADM.Quantum.DensityCov
