import WickScaleSplit

/-!
# Covariance of the parity extension and its exact unitary group

A unitary intertwining the gradings pushes the test graph to the new test
graph with the vertical coordinate scaled by any nonzero real number. The
same transformation then applies to the selected self-adjoint graph and
the unitary group. This does not require uniqueness of self-adjoint extensions.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {B : LinearPMap ℂ F F} {Q : F ≃ₗᵢ[ℂ] F}
  {W : E ≃ₗᵢ[ℂ] F} {r : ℝ}

/-- Scale the vertical coordinate of a graph under a unitary identification. -/
def transport (W : E ≃ₗᵢ[ℂ] F) (r : ℝ) (p : E × E) : F × F :=
  (W p.1, (r:ℂ) • W p.2)

theorem transport_continuous (W : E ≃ₗᵢ[ℂ] F) (r : ℝ) : Continuous (transport W r) :=
  (W.continuous.comp continuous_fst).prodMk
    ((W.continuous.comp continuous_snd).const_smul _)

theorem transport_symm (hr : r ≠ 0) (p : E × E) :
    transport W.symm r⁻¹ (transport W r p) = p := by
  simp only [transport, map_smul, LinearIsometryEquiv.symm_apply_apply, Complex.ofReal_inv,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr), Prod.mk.eta]

theorem transport_inverse (hr : r ≠ 0) (p : F × F) :
    transport W r (transport W.symm r⁻¹ p) = p := by
  simp only [transport, map_smul, LinearIsometryEquiv.apply_symm_apply, Complex.ofReal_inv,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr), Prod.mk.eta]

/-- Agreement on both original graphs, with sign-preserving parity. -/
structure Identifies (A : LinearPMap ℂ E E) (P : E ≃ₗᵢ[ℂ] E)
    (B : LinearPMap ℂ F F) (Q : F ≃ₗᵢ[ℂ] F) (W : E ≃ₗᵢ[ℂ] F) (r : ℝ) : Prop where
  ne : r ≠ 0
  parity : ∀ x, W (P x) = Q (W x)
  graph : ∀ p, p ∈ A.graph ↔ transport W r p ∈ B.graph

namespace Identifies
variable (j : Identifies A P B Q W r)
include j

theorem symm : Identifies B Q A P W.symm r⁻¹ where
  ne := inv_ne_zero j.ne
  parity y := by
    apply W.injective
    rw [W.apply_symm_apply, j.parity, W.apply_symm_apply]
  graph p := by rw [j.graph, transport_inverse j.ne]

theorem closure (p : E × E) (hp : p ∈ A.graph.topologicalClosure) :
    transport W r p ∈ B.graph.topologicalClosure := by
  have hm : Set.MapsTo (transport W r) (A.graph : Set (E × E)) (B.graph : Set (F × F)) :=
    fun q hq => (j.graph q).mp hq
  exact hm.closure (transport_continuous W r) hp

variable [CompleteSpace E] [CompleteSpace F] (h : Data A P) (k : Data B Q)

theorem extend {x y : E} (hg : (x,y) ∈ h.op.graph) :
    (W x, (r:ℂ) • W y) ∈ k.op.graph := by
  apply k.graph_split.mpr
  constructor
  · have ht := j.closure _ (h.parity_even hg)
    simp only [transport, map_add, map_sub, j.parity, smul_sub] at ht
    rw [map_smul]
    exact ht
  · intro a b hab
    have hu := (j.symm.graph (a,b)).mp hab
    have hv := h.adjoint_test hg hu
    have he := congrArg (fun z : ℂ => (r:ℂ) * z) hv
    change (r:ℂ) * ⟪((r⁻¹:ℝ):ℂ) • W.symm b, x⟫_ℂ =
      (r:ℂ) * ⟪W.symm a, y⟫_ℂ at he
    rw [inner_smul_left, Complex.conj_ofReal, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr j.ne)] at he
    rw [inner_smul_right]
    rw [← W.inner_map_map (W.symm b) x, ← W.inner_map_map (W.symm a) y,
      W.apply_symm_apply, W.apply_symm_apply] at he
    exact he

theorem lifted : Identifies h.op P k.op Q W r where
  ne := j.ne
  parity := j.parity
  graph p := by
    rcases p with ⟨x,y⟩
    refine ⟨fun hh => j.extend h k hh, fun hg => ?_⟩
    have ht : transport W.symm r⁻¹ (transport W r (x,y)) ∈ h.op.graph :=
      j.symm.extend k h (x := W x) (y := (r:ℂ) • W y) hg
    rwa [transport_symm j.ne] at ht

theorem cayley (a : ℝ) (x : E) :
    k.cayley a (W x) = W (h.cayley (r*a) x) := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨v, hv, hq⟩ := h.ranges (mul_ne_zero j.ne ha) x
  have hm := k.cayley_of_graph a (j.extend h k (h.graph_apply v))
  rw [Matches, smul_smul, show z a * (r:ℂ) = z (r*a) by
    rw [z, z, Complex.ofReal_mul]; ring, ← map_smul, ← map_sub, ← map_add, hv, hq] at hm
  exact hm

theorem evolve (t : ℝ) (x : E) :
    k.evolve t (W x) = W (h.evolve (r*t) x) := by
  apply tendsto_nhds_unique (k.evolve_tendsto t (W x))
  apply (W.continuous.continuousAt.tendsto.comp (h.evolve_tendsto (r*t) x)).congr'
  have he (a : ℝ) (n : ℕ) :
      W ((h.cayley (r*a))^[n] x) = (k.cayley a)^[n] (W x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← j.cayley h k, ih]
  filter_upwards with n
  simpa only [mul_div_assoc', mul_neg, Function.comp_apply] using he (-t/(2*n)) n

end Identifies

#print axioms Identifies.lifted
#print axioms Identifies.evolve
end ParityCayley
