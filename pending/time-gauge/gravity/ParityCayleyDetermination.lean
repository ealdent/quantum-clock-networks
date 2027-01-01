import ParityCayleyEstimate
import Mathlib.Analysis.Calculus.MeanValue

/-!
Dense original Cayley range fixes the whole group from its strong derivative
on the original domain. No invariance of that domain under the group is needed.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

structure Generates (A : LinearPMap ℂ E E) (V : ℝ → E ≃ₗᵢ[ℂ] E) : Prop where
  add : ∀ s t : ℝ, ∀ x, V (s+t) x = V s (V t x)
  tangent : ∀ x : A.domain, HasDerivAt (fun t : ℝ => V t x.val) ((-Complex.I) • A x) 0

namespace Generates
variable {V : ℝ → E ≃ₗᵢ[ℂ] E} (g : Generates A V)
include g

theorem zero (x : E) : V 0 x = x := by
  apply (V 0).injective
  rw [← g.add, zero_add]

theorem derivative (t : ℝ) (x : A.domain) :
    HasDerivAt (fun s : ℝ => V s x.val) ((-Complex.I) • V t (A x)) t := by
  have ht := ((V t).continuous.tendsto _).comp
    (hasDerivAt_iff_tendsto_slope_zero.mp (g.tangent x))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [Function.comp_def, zero_add, g.zero, ← Complex.coe_smul, map_smul, map_sub] at ht
  simpa only [g.add, Complex.coe_smul] using ht

theorem derivative_shift (t : ℝ) (x : A.domain) :
    HasDerivAt (fun s : ℝ => V s (V t x.val)) ((-Complex.I) • V t (A x)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp (g.derivative t x)
  simp only [zero_add, g.zero]
  simpa only [add_comm t, g.add] using ht

/-- The orbit of a test vector satisfies the adjoint equation against
the entire closed graph. -/
theorem transfer (t : ℝ) (x : A.domain) {a c : E}
    (hac : (a,c) ∈ A.graph.topologicalClosure) :
    ⟪c, V t x.val⟫_ℂ = ⟪a, V t (A x)⟫_ℂ := by
  let K := {p : E × E | ⟪p.2, V t x.val⟫_ℂ = ⟪p.1, V t (A x)⟫_ℂ}
  have hc : IsClosed K := isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const)
  suffices ha : (A.graph : Set (E × E)) ⊆ K from closure_minimal ha hc hac
  rintro ⟨u,v⟩ huv
  obtain ⟨r, hr, hv⟩ := A.mem_graph_iff.mp huv
  change r.val = u at hr
  change A r = v at hv
  subst u v
  change ⟪A r, V t x.val⟫_ℂ = ⟪r.val, V t (A x)⟫_ℂ
  have hi := HasDerivAt.inner ℂ (g.tangent r) (g.derivative_shift t x)
  simp only [inner_smul_right, inner_smul_left, LinearIsometryEquiv.inner_map_map,
    g.zero, map_neg, Complex.conj_I, neg_neg] at hi
  have hz := hi.unique (hasDerivAt_const 0 ⟪r.val, V t x.val⟫_ℂ)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show Complex.I *
    (⟪A r, V t x.val⟫_ℂ - ⟪r.val, V t (A x)⟫_ℂ) = 0 from ?_)).resolve_left Complex.I_ne_zero
  linear_combination hz

end Generates

namespace Data
variable [CompleteSpace E] (h : Data A P)

theorem generates : Generates A h.evolve where
  add := h.evolve_add
  tangent x := by simpa only [h.evolve_zero] using h.evolve_derivative 0 x

theorem evolve_unique (hd : DenseRange (input A 1)) {V : ℝ → E ≃ₗᵢ[ℂ] E}
    (g : Generates A V) : V = h.evolve := by
  funext t
  apply LinearIsometryEquiv.ext
  intro w
  refine congrFun (Continuous.ext_on h.dense (V t).continuous (h.evolve t).continuous ?_) w
  intro u hu
  let x : A.domain := ⟨u, hu⟩
  apply (h.evolve t).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply h.dense.eq_of_inner_right
  intro a
  let f : ℝ → ℂ := fun s => ⟪h.evolve s a.val, V s x.val⟫_ℂ
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have hs := h.evolve_graph s (x := a.val) (y := A a)
      (LinearPMap.le_graph_of_le h.extends_operator (A.mem_graph_iff.mpr ⟨a,rfl,rfl⟩))
    rw [h.graph_closure hd] at hs
    have he := g.transfer s x hs
    have hi := HasDerivAt.inner ℂ (h.evolve_derivative s a) (g.derivative s x)
    simp only [inner_smul_left, inner_smul_right, he, map_neg, Complex.conj_I, neg_neg,
      neg_mul, neg_add_cancel] at hi
    exact hi
  have ht := is_const_of_deriv_eq_zero (f := f) (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  rw [← (h.evolve t).inner_map_map a.val ((h.evolve t).symm (V t u)),
    LinearIsometryEquiv.apply_symm_apply]
  simpa only [f, h.evolve_zero, g.zero] using ht

end Data

#print axioms Generates.transfer
#print axioms Data.evolve_unique
end ParityCayley
