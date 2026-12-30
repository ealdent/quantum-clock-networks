import GowdySpectrumEigenbasis

/-!
# The full domain in energy coordinates

A closed symmetric operator carrying a complete orthonormal eigenfamily
has exactly the maximal weighted square-summability domain. The reverse
graph inclusion follows by summing finite graphs in the product topology.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*}


def IsEigenvalue (T : LinearPMap ℂ E E) (z : ℂ) : Prop :=
  ∃ x : E, x ≠ 0 ∧ (x,z • x) ∈ T.graph

/-- Bounded, everywhere-defined inverse of `T-zI`, in graph form. -/
def InResolvent (T : LinearPMap ℂ E E) (z : ℂ) : Prop :=
  ∃ R : E →L[ℂ] E, ∀ x y : E, (x,y) ∈ T.graph ↔ R (y-z • x) = x

structure Diagonal (T : LinearPMap ℂ E E) (b : HilbertBasis ι ℂ E) (eig : ι → ℝ) : Prop where
  closed : IsClosed (T.graph : Set (E × E))
  symmetric : T.IsFormalAdjoint T
  eigen : ∀ i, (b i,(eig i:ℂ) • b i) ∈ T.graph

namespace Coordinates

variable (b : HilbertBasis ι ℂ E)

theorem ext {x y : E} (e : ∀ i, ⟪b i,x⟫_ℂ = ⟪b i,y⟫_ℂ) : x = y := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,e]

theorem hasSum (x : E) : HasSum (fun i => ⟪b i,x⟫_ℂ • b i) x := by
  simpa only [HilbertBasis.repr_apply_apply] using b.hasSum_repr x

theorem norm_sq (x : E) : HasSum (fun i => ‖⟪b i,x⟫_ℂ‖^2) (‖x‖^2) := by
  have h : Tendsto (fun t : Finset ι => ∑ i ∈ t, ⟪b i,x⟫_ℂ • b i) atTop (𝓝 x) :=
    hasSum b x
  exact (h.norm.pow 2).congr' (Eventually.of_forall fun t =>
    b.orthonormal.orthogonalFamily.norm_sum (fun i => ⟪b i,x⟫_ℂ) t)

theorem realize [CompleteSpace E] {f : ι → ℂ} (h : Summable fun i => ‖f i‖^2) :
    ∃ x : E, ∀ i, ⟪b i,x⟫_ℂ = f i := by
  have hsum := (b.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable f).mpr h
  change Summable (fun i => f i • b i) at hsum
  refine ⟨∑' i, f i • b i,fun i => ?_⟩
  have he := hsum.hasSum.mapL (innerSL ℂ (b i))
  change HasSum (fun j => ⟪b i,f j • b j⟫_ℂ) _ at he
  classical
  change (innerSL ℂ (b i)) _ = _
  rw [←he.tsum_eq,tsum_eq_single i]
  · rw [inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,if_pos rfl,mul_one]
  · intro j hj
    rw [inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,if_neg hj.symm,mul_zero]

end Coordinates
namespace Diagonal
variable {T : LinearPMap ℂ E E} {b : HilbertBasis ι ℂ E} {eig : ι → ℝ}
  (h : Diagonal T b eig)
include h

theorem graph (x y : E) : (x,y) ∈ T.graph ↔
    ∀ i, ⟪b i,y⟫_ℂ = (eig i:ℂ) * ⟪b i,x⟫_ℂ := by
  constructor
  · intro e i
    obtain ⟨u,hu,eu⟩ := T.mem_graph_iff.mp e
    obtain ⟨v,hv,ev⟩ := T.mem_graph_iff.mp (h.eigen i)
    have hi := h.symmetric v u
    change v.val = b i at hv
    change T v = (eig i:ℂ) • b i at ev
    change u.val = x at hu
    change T u = y at eu
    rw [hv,ev,hu,eu,inner_smul_left,Complex.conj_ofReal] at hi
    exact hi.symm
  · intro e
    have ht := (Coordinates.hasSum b x).prodMk (Coordinates.hasSum b y)
    refine h.closed.mem_of_tendsto ht (Eventually.of_forall fun t => ?_)
    change (∑ i ∈ t, (⟪b i,x⟫_ℂ • b i,⟪b i,y⟫_ℂ • b i)) ∈ T.graph
    apply T.graph.sum_mem
    intro i _
    rw [e,mul_comm,mul_smul]
    exact T.graph.smul_mem _ (h.eigen i)

theorem domain [CompleteSpace E] (x : E) :
    x ∈ T.domain ↔ Summable (fun i => ‖(eig i:ℂ) * ⟪b i,x⟫_ℂ‖^2) := by
  constructor
  · intro hx
    have e := (h.graph x _).mp (T.mem_graph ⟨x,hx⟩)
    simp_rw [←e]
    exact (Coordinates.norm_sq _ _).summable
  · intro hx
    obtain ⟨y,e⟩ := Coordinates.realize b hx
    obtain ⟨z,hz,_⟩ := T.mem_graph_iff.mp ((h.graph _ _).mpr e)
    change z.val = x at hz
    rw [←hz]
    exact z.property

theorem eigenvalue_iff (z : ℂ) : IsEigenvalue T z ↔ ∃ i, (eig i:ℂ) = z := by
  constructor
  · rintro ⟨x,hx,e⟩
    by_contra! hne
    apply hx
    apply Coordinates.ext b
    intro i
    have eq := (h.graph _ _).mp e i
    rw [inner_smul_right] at eq
    rw [inner_zero_right]
    exact (mul_eq_mul_right_iff.mp eq).resolve_left (hne i).symm
  · rintro ⟨i,rfl⟩
    exact ⟨b i,norm_ne_zero_iff.mp (by rw [b.orthonormal.1]; exact one_ne_zero),h.eigen i⟩

#print axioms graph
#print axioms domain
#print axioms eigenvalue_iff
end Diagonal
end ADM.Gowdy.Operator.Spectrum
