import ClockFlow.Compressed

/-! Every experiment using finitely many specified vectors and
detunings has an exact finite realization, including adaptive branches
when the list contains every intermediate input and output vector. -/
noncomputable section
namespace ClockFlow.Compression
open Module Submodule
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

theorem finite_mimic (K : End ℝ E) (h : K.IsSymmetric) (p : positive K) (v : ι → E) :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ finrank ℝ S ≤ Fintype.card ι ∧
      ∃ (F : End ℝ S) (x : ι → S),
        F.IsSymmetric ∧ positive F ∧ Function.Bijective F ∧
        (∀ i, (x i:E) = v i) ∧
        (∀ i j, inner ℝ (x i) (x j) = inner ℝ (v i) (v j)) ∧
        (∀ i (z : ℝ), K (v i) = z • v i → F (x i) = z • x i) ∧
        (∀ i j z, 0 ≤ z → solve K z (v i) (v j) →
          ∀ y, solve F z (x i) y ↔ y = x j) := by
  let S := span ℝ (Set.range v)
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  let x := fun i => (⟨v i,subset_span (Set.mem_range_self i)⟩ : S)
  have q := p.shrink_pos S
  refine ⟨S,inferInstance,finrank_range_le_card v,shrink S K,x,symmetric S h,q,
    ⟨q.inject,LinearMap.injective_iff_surjective.mp q.inject⟩,fun _ => rfl,fun _ _ => rfl,
    fun i _ k => eigen S (x i) k,?_⟩
  intro i j z lo step y
  have a := preserve S (x i) (x j) step
  exact ⟨fun b => (q.unique lo (x i)).unique b a,fun e => e.symm ▸ a⟩

end ClockFlow.Compression
