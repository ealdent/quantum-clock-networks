import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Formal.RingGap

/-!
A fixed number of rows suffices for every point in a compact convex
hull. This is a finite-dimensional statement about terminal observations.
It places no bound on the number of outcomes or the protocol depth.
-/
noncomputable section
namespace RingSix
open Finset RingGap

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {S : Set Z} {x : Z}

abbrev Seats (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  Fin (Module.finrank ℝ Z + 1)

theorem bounded_hull (h : x ∈ convexHull ℝ S) :
    ∃ (v : Seats Z → Z) (w : Seats Z → ℝ), (∀ i, v i ∈ S) ∧ w ∈ stdSimplex ℝ (Seats Z) ∧
      ∑ i, w i • v i = x := by
  obtain ⟨J,inst,z,p,m,u,pos,s,e⟩ := eq_pos_convex_span_of_mem_convexHull h
  have n : Nonempty J := by
    by_contra! r
    simp at s
  have k : Fintype.card J ≤ Fintype.card (Seats Z) := by
    rw [Fintype.card_fin]
    exact u.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le k
  let v := Function.extend a z (fun _ => z (Classical.arbitrary J))
  let w := Function.extend a p (fun _ => 0)
  have zero (i) (hi : i ∉ Set.range a) : w i = 0 := Function.extend_apply' _ _ _ hi
  have inS (j) : z j ∈ S := m (Set.mem_range_self _)
  refine ⟨v,w,?_,⟨?_,?_⟩,?_⟩
  · intro i
    by_cases b : i ∈ Set.range a
    · obtain ⟨j,rfl⟩ := b
      rw [show v (a j) = z j from a.injective.extend_apply _ _ _]
      exact inS _
    rw [show v i = z (Classical.arbitrary J) from Function.extend_apply' _ _ _ b]
    exact inS _
  · intro i
    by_cases b : i ∈ Set.range a
    · obtain ⟨j,rfl⟩ := b
      rw [show w (a j) = p j from a.injective.extend_apply _ _ _]
      exact (pos _).le
    exact (zero _ b).ge
  · exact (Fintype.sum_of_injective a a.injective p w zero
      (fun j => (a.injective.extend_apply _ _ j).symm)).symm.trans s
  exact (Fintype.sum_of_injective a a.injective (fun j => p j • z j) (fun i => w i • v i)
    (fun i hi => by simp [zero i hi])
    (fun j => by simp only [v,w,a.injective.extend_apply])).symm.trans e

theorem compact_hull (c : IsCompact S) : IsCompact (convexHull ℝ S) := by
  let V := {v : Seats Z → Z | ∀ i, v i ∈ S}
  let F (t : (Seats Z → Z) × (Seats Z → ℝ)) := ∑ i, t.2 i • t.1 i
  have k : IsCompact V := isCompact_pi_infinite (fun _ => c)
  have eq : convexHull ℝ S = F '' (V ×ˢ stdSimplex ℝ (Seats Z)) := by
    ext y
    constructor
    · intro h
      obtain ⟨v,w,m,p,e⟩ := bounded_hull h
      exact ⟨(v,w),⟨m,p⟩,e⟩
    rintro ⟨⟨v,w⟩,⟨m,p⟩,rfl⟩
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => p.1 i) p.2
      (fun i _ => subset_convexHull ℝ _ (m i))
  rw [eq]
  exact (k.prod (isCompact_stdSimplex _)).image (by unfold F; fun_prop)

omit [FiniteDimensional ℝ Z] in
theorem hull_face (a : Z →ₗ[ℝ] ℝ) (p : ∀ y ∈ S, 0 ≤ a y)
    (h : x ∈ convexHull ℝ S) (e : a x = 0) : x ∈ convexHull ℝ {y ∈ S | a y = 0} := by
  obtain ⟨J,inst,z,w,m,_,pos,s,rfl⟩ := eq_pos_convex_span_of_mem_convexHull h
  have k (j) : z j ∈ S := m (Set.mem_range_self _)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  have q := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (pos i).le (p _ (k i)))).mp e
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => (pos i).le) s
  exact fun i _ => subset_convexHull ℝ _ ⟨k i,(mul_eq_zero.mp (q i (mem_univ _))).resolve_left (pos i).ne'⟩

omit [FiniteDimensional ℝ Z] in
theorem hull_nonneg (a : Z →ₗ[ℝ] ℝ) (p : ∀ y ∈ S, 0 ≤ a y)
    (h : x ∈ convexHull ℝ S) : 0 ≤ a x := by
  obtain ⟨J,inst,z,w,m,_,pos,_,rfl⟩ := eq_pos_convex_span_of_mem_convexHull h
  simp only [map_sum,map_smul,smul_eq_mul]
  exact sum_nonneg fun i _ => mul_nonneg (pos i).le (p _ (m (Set.mem_range_self _)))

theorem hull_history {V : Type*} {T : History V} (f : V → Z)
    (c : IsCompact S) (fair : ∀ a : Z →ₗ[ℝ] ℝ, T.Fair fun i => a (f i))
    (leaf : ∀ i, T.terminal i → f i ∈ S) (i : V) : f i ∈ convexHull ℝ S := by
  by_contra n
  obtain ⟨a,r,u,p⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    (compact_hull c).isClosed n
  exact p.not_ge (T.compare (fair a.toLinearMap) (T.constant r)
    (fun j h => (u _ (subset_convexHull ℝ _ (leaf j h))).le) i)

end RingSix
