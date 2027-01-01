import ParityCayleyEstimate
import Mathlib.Tactic.FunProp

/-!
# Which parity boundary condition did the reflection impose?

The scale-one extension has a coordinate-free characterization. Its even
input component lies in the original graph closure. The full pair obeys
the adjoint equation, hence so does its odd component. Only the former
condition involves the closure of the initial graph.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

def packSum (P : E ≃ₗᵢ[ℂ] E) (p : E × E) : E :=
  (p.1 - Complex.I • p.2) + P (p.1 + Complex.I • p.2)

def unpackSum (P : E ≃ₗᵢ[ℂ] E) (v : E) : E × E :=
  ((1/2:ℂ) • (v + P v), (Complex.I/2) • (v - P v))

def rangeSum (A : LinearPMap ℂ E E) (P : E ≃ₗᵢ[ℂ] E) : Submodule ℂ E :=
  LinearMap.range (input A 1 + twisted A P 1)

theorem packed (x : A.domain) :
    (input A 1 + twisted A P 1) x = packSum P (x.val,A x) := by
  rw [LinearMap.add_apply, input_apply, twisted_apply, z_one]
  rfl

namespace Data

variable (h : Data A P)
include h

theorem unpack_packed (x y : E) :
    unpackSum P (packSum P (x,y)) = (x+P x, y-P y) := by
  simp only [unpackSum, packSum, map_add, map_sub, map_smul, h.invol]
  apply Prod.ext
  · dsimp only
    module
  · dsimp only
    rw [show x - Complex.I • y + (P x + Complex.I • P y) -
          (P x - Complex.I • P y + (x + Complex.I • y)) =
        (-2*Complex.I) • (y-P y) by module, smul_smul,
      show Complex.I / 2 * (-2 * Complex.I) = 1 by
        linear_combination -Complex.I_mul_I, one_smul]

theorem unpack_closed {v : E} (hv : v ∈ (rangeSum A P).topologicalClosure) :
    unpackSum P v ∈ A.graph.topologicalClosure := by
  have ht : Set.MapsTo (unpackSum P) (rangeSum A P : Set E) (A.graph : Set (E × E)) := by
    rintro _ ⟨x, rfl⟩
    rw [packed, h.unpack_packed, sub_eq_add_neg]
    exact A.graph.add_mem (A.mem_graph x) (h.odd x)
  exact ht.closure (by unfold unpackSum; fun_prop) hv

theorem pack_closed {x y : E} (he : (x + P x, y - P y) ∈ A.graph.topologicalClosure) :
    packSum P (x,y) ∈ (rangeSum A P).topologicalClosure := by
  let m (p : E × E) := (1/2:ℂ) • packSum P p
  have ht : Set.MapsTo m (A.graph : Set (E × E)) (rangeSum A P : Set E) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨u, hu, hv⟩ := A.mem_graph_iff.mp hab
    change u.val = a at hu
    change A u = b at hv
    subst a b
    exact (rangeSum A P).smul_mem _ ⟨u, packed u⟩
  have hc : Continuous m := by unfold m packSum; fun_prop
  have hm : m (x + P x, y - P y) = packSum P (x,y) := by
    simp only [m, packSum, map_add, map_sub, map_smul, h.invol]
    module
  rw [← hm]
  exact ht.closure hc he

variable [CompleteSpace E]

theorem parity_even {x y : E} (hg : (x,y) ∈ h.op.graph) :
    (x + P x, y - P y) ∈ A.graph.topologicalClosure := by
  let K := (rangeSum A P)ᗮᗮ
  let m := x - Complex.I • y
  let w := P (x + Complex.I • y)
  have hm : P (K.reflection m) = x + Complex.I • y := h.graph_iff.mp hg
  have he : K.reflection m = w := by
    apply P.injective
    exact hm.trans (h.invol _).symm
  have hc : packSum P (x,y) ∈ (rangeSum A P).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    change m + w ∈ K
    apply (Submodule.reflection_eq_self_iff _).mp
    rw [← he, map_add, Submodule.reflection_reflection, add_comm]
  rw [← h.unpack_packed]
  exact h.unpack_closed hc

theorem adjoint_test {x y : E} (hg : (x,y) ∈ h.op.graph)
    {a b : E} (ha : (a,b) ∈ A.graph) : ⟪b,x⟫_ℂ = ⟪a,y⟫_ℂ :=
  (h.graph_matches.mp (LinearPMap.le_graph_of_le h.extends_operator ha)).symmetry
    (h.graph_matches.mp hg) one_ne_zero

theorem graph_split {x y : E} : (x,y) ∈ h.op.graph ↔
    (x + P x, y - P y) ∈ A.graph.topologicalClosure ∧
      ∀ a b, (a,b) ∈ A.graph → ⟪b,x⟫_ℂ = ⟪a,y⟫_ℂ := by
  refine ⟨fun hg => ⟨h.parity_even hg, fun _ _ => h.adjoint_test hg⟩, ?_⟩
  rintro ⟨he,ha⟩
  let K := (rangeSum A P)ᗮᗮ
  let m := x - Complex.I • y
  let w := P (x + Complex.I • y)
  have h₁ : m + w ∈ K := by
    unfold K
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact h.pack_closed he
  have hi (v : A.domain) : ⟪input A 1 v, m⟫_ℂ = ⟪twisted A P 1 v, w⟫_ℂ := by
    have hu := inner_eq 1 (ha _ _ (A.mem_graph v))
    rw [z_one] at hu
    unfold w
    rw [input_apply, twisted_apply, z_one, P.inner_map_map]
    exact hu
  have h₂ : m - w ∈ Kᗮ := by
    apply (rangeSum A P)ᗮ.le_orthogonal_orthogonal
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu, hv⟩ := h.swap 1 v
    have hc := hi u
    rw [hu, hv] at hc
    rw [LinearMap.add_apply, inner_add_left, inner_sub_right _ m w, inner_sub_right _ m w, hc, hi v]
    ring
  have hj : K.reflection m = w := by
    apply smul_right_injective E (two_ne_zero : (2:ℂ) ≠ 0)
    change (2:ℂ) • K.reflection m = (2:ℂ) • w
    rw [two_smul, two_smul]
    calc
      _ = K.reflection (m+w) + K.reflection (m-w) := by rw [map_add, map_sub _ m w]; abel
      _ = _ := by
        rw [Submodule.reflection_mem_subspace_eq_self h₁,
          Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg h₂]
        abel
  apply h.graph_iff.mpr
  exact (congrArg P hj).trans (h.invol _)

end Data

#print axioms Data.graph_split
end ParityCayley
