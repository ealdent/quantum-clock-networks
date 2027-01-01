import ParityCayleyBase

/-!
The parity-twisted partially defined Cayley transform is an involution. Its
sum and difference spaces are orthogonal, so reflection in the closed sum
space gives a unitary involution on the entire ambient Hilbert space.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

def input (A : LinearPMap ℂ E E) (b : ℝ) : A.domain →ₗ[ℂ] E :=
  A.domain.subtype - z b • A.toFun

def output (A : LinearPMap ℂ E E) (b : ℝ) : A.domain →ₗ[ℂ] E :=
  A.domain.subtype + z b • A.toFun

def twisted (A : LinearPMap ℂ E E) (P : E ≃ₗᵢ[ℂ] E) (b : ℝ) : A.domain →ₗ[ℂ] E :=
  P.toLinearEquiv.toLinearMap.comp (output A b)

theorem input_apply (b : ℝ) (x : A.domain) : input A b x = x.val - z b • A x := rfl
theorem output_apply (b : ℝ) (x : A.domain) : output A b x = x.val + z b • A x := rfl
theorem twisted_apply (b : ℝ) (x : A.domain) : twisted A P b x = P (x.val + z b • A x) := rfl

namespace Data
variable (h : Data A P)
include h

theorem swap (b : ℝ) (x : A.domain) :
    ∃ y : A.domain, input A b y = twisted A P b x ∧ twisted A P b y = input A b x := by
  obtain ⟨y, hy, ha⟩ := A.mem_graph_iff.mp (h.odd x)
  change y.val = P x.val at hy
  change A y = -(P (A x)) at ha
  refine ⟨y, ?_, ?_⟩
  · rw [input_apply, twisted_apply, hy, ha, smul_neg, sub_neg_eq_add, map_add, map_smul]
  · rw [input_apply, twisted_apply, hy, ha, smul_neg, ← sub_eq_add_neg,
      map_sub, map_smul, h.invol, h.invol]

theorem preserve_inner (b : ℝ) (x y : A.domain) :
    ⟪input A b x, input A b y⟫_ℂ = ⟪twisted A P b x, twisted A P b y⟫_ℂ := by
  rw [twisted_apply, twisted_apply, P.inner_map_map]
  exact inner_eq b (h.symm x y)

theorem orthogonal (b : ℝ) (y : A.domain) :
    input A b y - twisted A P b y ∈ (LinearMap.range (input A b + twisted A P b))ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨x', hx', ht'⟩ := h.swap b x
  have hs := h.preserve_inner b x' y
  rw [hx', ht'] at hs
  rw [LinearMap.add_apply, inner_add_left, inner_sub_right, inner_sub_right,
    hs, h.preserve_inner b x y]
  ring

variable [CompleteSpace E]

/-- Reflect in the double orthogonal complement of the sum space, then
undo the parity twist. This chooses the negative sign on its complement. -/
def unitary (_h : Data A P) (b : ℝ) : E ≃ₗᵢ[ℂ] E :=
  (LinearMap.range (input A b + twisted A P b))ᗮᗮ.reflection.trans P

theorem on_graph (b : ℝ) (x : A.domain) : Matches (h.unitary b) b x.val (A x) := by
  let K := LinearMap.range (input A b + twisted A P b)
  let J := Kᗮᗮ.reflection
  let u := input A b x
  let v := twisted A P b x
  have hplus : J (u+v) = u+v :=
    Submodule.reflection_mem_subspace_eq_self (K.le_orthogonal_orthogonal ⟨x, rfl⟩)
  have hminus : J (u-v) = -(u-v) :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Kᗮ.le_orthogonal_orthogonal (h.orthogonal b x))
  have he : J u = v := by
    apply smul_right_injective E (two_ne_zero : (2:ℂ) ≠ 0)
    change (2:ℂ) • J u = (2:ℂ) • v
    rw [two_smul, two_smul]
    calc
      J u + J u = J (u+v) + J (u-v) := by rw [map_add, map_sub]; abel
      _ = v + v := by rw [hplus, hminus]; abel
  change P (J u) = x.val + z b • A x
  exact (congrArg P he).trans (h.invol _)

theorem twisted_inverse (b : ℝ) (w : E) : h.unitary b (P (h.unitary b w)) = P w := by
  unfold unitary
  simp only [LinearIsometryEquiv.trans_apply, h.invol, Submodule.reflection_reflection]

theorem matches_odd (b : ℝ) {x y : E} (hx : Matches (h.unitary b) b x y) :
    Matches (h.unitary b) b (P x) (-(P y)) := by
  have ht := h.twisted_inverse b (x - z b • y)
  unfold Matches at hx ⊢
  rw [hx, map_add, map_smul, map_sub, map_smul] at ht
  rw [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  exact ht

end Data

#print axioms Data.on_graph
#print axioms Data.matches_odd
end ParityCayley
