import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Finite-dimensional convex hulls of compact sets are compact.
Use Carathéodory's theorem to express the hull as a **finite** union
of images of compact products. The zero-cardinality slice is empty. -/
namespace PathMoments
open Set MeasureTheory Module
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def blends (S : Set E) (n : ℕ) : Set E :=
  (fun t : (Fin n → E) × (Fin n → ℝ) => ∑ i, t.2 i • t.1 i) ''
    ({z | ∀ i, z i ∈ S} ×ˢ stdSimplex ℝ (Fin n))

omit [FiniteDimensional ℝ E] in
theorem compact_blends {S : Set E} (h : IsCompact S) (n : ℕ) : IsCompact (blends S n) := by
  have t : IsCompact {z : Fin n → E | ∀ i, z i ∈ S} := isCompact_pi_infinite fun _ => h
  exact (t.prod (isCompact_stdSimplex _)).image (by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem in_hull (S : Set E) (n : ℕ) : blends S n ⊆ convexHull ℝ S := by
  rintro x ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
  exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
    (fun i _ => subset_convexHull ℝ S (hz i))

theorem finite_blend {S : Set E} {x : E} (h : x ∈ convexHull ℝ S) :
    ∃ n : ℕ, n+1 ≤ finrank ℝ E + 1 ∧
      ∃ (z : Fin (n+1) → E) (p : Fin (n+1) → ℝ), (∀ i, z i ∈ S) ∧
      Function.Injective z ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧ (∑ i, p i • z i) = x := by
  obtain ⟨ι,inst,f,w,v,a,b,c,d⟩ := eq_pos_convex_span_of_mem_convexHull h
  have nz : Fintype.card ι ≠ 0 := by
    intro e
    haveI := Fintype.card_eq_zero_iff.mp e
    simp at c
  obtain ⟨n,t⟩ := Nat.exists_eq_succ_of_ne_zero nz
  let j := (Fintype.equivFinOfCardEq t).symm
  have l := a.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  refine ⟨n,t.ge.trans l,f ∘ j,w ∘ j,fun i => v (mem_range_self (j i)),
    a.injective.comp j.injective,fun i => b _,(j.sum_comp w).trans c,?_⟩
  exact (j.sum_comp (fun i => w i • f i)).trans d

theorem compact_hull {S : Set E} (h : IsCompact S) : IsCompact (convexHull ℝ S) := by
  have e : convexHull ℝ S = ⋃ n ∈ {k | k ≤ finrank ℝ E + 1}, blends S n := by
    refine Subset.antisymm ?_ (iUnion_subset fun n => iUnion_subset fun _ => in_hull S n)
    intro x hx
    obtain ⟨n,hn,z,p,v,_,hp,sp,g⟩ := finite_blend hx
    exact mem_iUnion₂.mpr ⟨n+1,hn,⟨z,p⟩,⟨v,fun i => (hp i).le,sp⟩,g⟩
  rw [e]
  exact (finite_le_nat _).isCompact_biUnion fun _ _ => compact_blends h _

end
end PathMoments
