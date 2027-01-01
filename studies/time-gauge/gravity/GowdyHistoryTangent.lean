import GowdyHistoryAutonomous
import GowdyProductKernel

/-! # Identifying a strong tangent from a self-adjoint graph core

A difference quotient can converge along only one sequence of times.
Unitarity still fixes its inner product with each core vector. The graph
closure and the adjoint then identify the tangent without any continuity
or composition hypothesis on the unitary family.
-/

noncomputable section
namespace ADM.Gowdy.History
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One differentiable test orbit determines the corresponding matrix element
of any strong limit of difference quotients. -/
theorem tangent_pair (a : ℝ) (U : ℝ → Product.Op E) (hi : ∀ y, U a y = y)
    {y z : E} (hy : HasDerivAt (fun r => U r y) ((-Complex.I) • z) a)
    {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} (ht : Tendsto t l (𝓝[≠] a))
    {x v : E} (hv : Tendsto (fun n => (t n - a)⁻¹ • (U (t n) x - x)) l (𝓝 v)) :
    ⟪Complex.I • v,y⟫_ℂ = ⟪x,z⟫_ℂ := by
  have hu : Tendsto (fun n => U (t n) y) l (𝓝 y) := by
    have h := hy.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
    rw [hi] at h
    exact h
  have hs := (hasDerivAt_iff_tendsto_slope.mp hy).comp ht
  have h := (hv.inner (𝕜 := ℂ) hu).add
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hs)
  have hz : ⟪v,y⟫_ℂ + ⟪x,(-Complex.I) • z⟫_ℂ = 0 := by
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)
    simp only [Function.comp_apply,slope_def_module,hi,← Complex.coe_smul (t n - a)⁻¹,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_sub_left,inner_sub_right,
      LinearIsometryEquiv.inner_map_map]
    ring
  rw [inner_smul_right,neg_mul,← sub_eq_add_neg] at hz
  rw [inner_smul_left,Complex.conj_I,sub_eq_zero.mp hz,← mul_assoc,neg_mul,
    Complex.I_mul_I,neg_neg,one_mul]

variable [CompleteSpace E]

/-- Testing the adjoint identity on a generating set of a graph core suffices
for membership in the graph of a self-adjoint operator. -/
theorem graph_of_core (H : LinearPMap ℂ E E) (hh : IsSelfAdjoint H)
    (hd : Dense (H.domain : Set E)) (S : Set (E × E))
    (hc : (Submodule.span ℂ S).topologicalClosure = H.graph)
    {x y : E} (he : ∀ z w : E, (z,w) ∈ S → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ) :
    (x,y) ∈ H.graph := by
  have hclosed : IsClosed {p : E × E | ⟪y,p.1⟫_ℂ = ⟪x,p.2⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have htest (u : H.domain) : ⟪y,u.val⟫_ℂ = ⟪x,H u⟫_ℂ := by
    have hu : (u.val,H u) ∈ (Submodule.span ℂ S).topologicalClosure := by
      rw [hc]
      exact H.mem_graph_iff.mpr ⟨u,rfl,rfl⟩
    refine closure_minimal (s := (Submodule.span ℂ S : Set (E × E))) ?_ hclosed hu
    intro p hp
    change ⟪y,p.1⟫_ℂ = ⟪x,p.2⟫_ℂ
    induction hp using Submodule.span_induction with
    | mem p hp => exact he _ _ hp
    | zero => simp
    | add p q _ _ hp hq => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,hp,hq]
    | smul c p _ hp => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,hp]
  have hx : x ∈ H.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists x ⟨y,htest⟩
  rw [← LinearPMap.isSelfAdjoint_def.mp hh]
  exact H.adjoint.mem_graph_iff.mpr ⟨⟨x,hx⟩,rfl,
    LinearPMap.adjoint_apply_eq hd ⟨x,hx⟩ htest⟩

/-- Every strong subsequential tangent is the prescribed generator action.
The times may approach the base point from either side. -/
theorem tangent_graph (H : LinearPMap ℂ E E) (hh : IsSelfAdjoint H)
    (hd : Dense (H.domain : Set E)) (S : Set (E × E))
    (hc : (Submodule.span ℂ S).topologicalClosure = H.graph)
    (a : ℝ) (U : ℝ → Product.Op E) (hi : ∀ y, U a y = y)
    (hs : ∀ x y, (x,y) ∈ S → HasDerivAt (fun r => U r x) ((-Complex.I) • y) a)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] a))
    {x v : E} (hv : Tendsto (fun n => (t n - a)⁻¹ • (U (t n) x - x)) atTop (𝓝 v)) :
    (x,Complex.I • v) ∈ H.graph :=
  graph_of_core H hh hd S hc fun y z hy => tangent_pair a U hi (hs y z hy) ht hv

#print axioms tangent_pair
#print axioms graph_of_core
#print axioms tangent_graph

end ADM.Gowdy.History
