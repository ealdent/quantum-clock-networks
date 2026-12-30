import ModularTime.CliffPush
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
variable {I : Type*} {X : I → H} {n : ℕ}

theorem bound [Module.Finite ℂ (span ℂ (range X))]
    {L : Finset I} (v : LinearIndepOn ℂ X (L:Set I)) :
    L.card ≤ Module.finrank ℂ (span ℂ (range X)) := by
  have t : LinearIndependent ℂ (fun i : L => X i) := v
  have b := finrank_span_eq_card t
  rw [Fintype.card_coe] at b
  rw [← b]
  apply Submodule.finrank_mono
  apply span_mono
  rintro _ ⟨x,rfl⟩
  exact mem_range_self _

theorem supplement [Module.Finite ℂ (span ℂ (range X))]
    (r : Module.finrank ℂ (span ℂ (range X)) ≤ n+2) {i j : I} (h : i≠j)
    (v : LinearIndepOn ℂ X {i,j}) :
    ∃ B : Finset I, B.card ≤ n ∧ ∀ t, X t ∈ span ℂ (X '' ({i,j} ∪ (B:Set I))) := by
  classical
  let d : ({i,j}:Set I) ⊆ univ := subset_univ _
  let L := v.extend d
  have z : LinearIndepOn ℂ X L := v.linearIndepOn_extend d
  have y : L.Finite := by
    by_contra w
    obtain ⟨t,p,e⟩ := Set.Infinite.exists_subset_card_eq w (n+3)
    have a := (bound (z.mono p)).trans r
    omega
  let K := y.toFinset
  have eq : (K:Set I)=L := y.coe_toFinset
  have a : ({i,j}:Finset I) ⊆ K := by
    apply Finset.coe_subset.mp
    rw [eq]
    simpa only [Finset.coe_insert,Finset.coe_singleton] using v.subset_extend d
  refine ⟨K \ {i,j}, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset a,Finset.card_pair h]
    have q : K.card ≤ n+2 := (bound (L:=K) (by rwa [eq])).trans r
    omega
  · have w : ({i,j}:Set I) ∪ ↑(K \ {i,j}) = L := by
      rw [Finset.coe_sdiff,Finset.coe_insert,Finset.coe_singleton,eq]
      have z' : ({i,j}:Set I) ⊆ L := v.subset_extend d
      exact Set.union_diff_cancel z'
    rw [w]
    exact fun t => v.image_subset_span_image_extend d (mem_image_of_mem _ (mem_univ t))

end ModularTime.Clifford

