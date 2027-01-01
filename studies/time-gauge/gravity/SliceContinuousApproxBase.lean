import SliceContinuousGeometry

/-! # Finite positive sample rules for arbitrary compact spaces -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

/-- Positive scalar weights, each supported near the indicated sample
in the finitely many observables that are currently being resolved. -/
structure Mesh (Ω : Type) [TopologicalSpace Ω] where
  sites : Finset Ω
  weight : ↥sites → C(Ω,ℝ)
  nonneg : ∀ i ξ, 0 ≤ weight i ξ
  total : ∑ i, weight i = 1

namespace Mesh

variable {S : Finset C(Ω,ℝ)} {δ : ℝ}

def Fine (b : Mesh Ω) (S : Finset C(Ω,ℝ)) (δ : ℝ) : Prop :=
  ∀ u ∈ S, ∀ i : ↥b.sites, ∀ ξ, b.weight i ξ ≠ 0 → |u i.val - u ξ| ≤ δ

theorem exists_fine (S : Finset C(Ω,ℝ)) (hd : 0 < δ) :
    ∃ b : Mesh Ω, b.Fine S δ := by
  classical
  let v (ξ : Ω) : ↥S → ℝ := fun u => u.val ξ
  have hv : Continuous v := continuous_pi fun u => u.val.continuous
  let U (ω : Ω) := {ξ | dist (v ω) (v ξ) < δ}
  have ho : ∀ ω, IsOpen (U ω) := fun ω => isOpen_lt (continuous_const.dist hv) continuous_const
  obtain ⟨s,hs⟩ := (isCompact_univ (X:=Ω)).elim_finite_subcover U ho
    (fun ξ _ => Set.mem_iUnion.mpr ⟨ξ,show dist (v ξ) (v ξ) < δ by simpa using hd⟩)
  let tent (i : ↥s) : C(Ω,ℝ) := ⟨fun ξ => max 0 (δ - dist (v i.val) (v ξ)),
    continuous_const.max (continuous_const.sub (continuous_const.dist hv))⟩
  let Z := ∑ i, tent i
  have hp (ξ : Ω) : 0 < Z ξ := by
    obtain ⟨ω,hω⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ ξ))
    obtain ⟨hi,ht⟩ := Set.mem_iUnion.mp hω
    change dist (v ω) (v ξ) < δ at ht
    simp only [Z,ContinuousMap.sum_apply]
    exact Finset.sum_pos' (fun i _ => le_max_left _ _)
      ⟨⟨ω,hi⟩,Finset.mem_univ _,(sub_pos.mpr ht).trans_le (le_max_right _ _)⟩
  let b (i : ↥s) : C(Ω,ℝ) := ⟨fun ξ => tent i ξ / Z ξ,
    (tent i).continuous.div Z.continuous (fun ξ => (hp ξ).ne')⟩
  have ht : ∑ i, b i = 1 := by
    ext ξ
    rw [ContinuousMap.sum_apply,ContinuousMap.one_apply]
    change ∑ i, tent i ξ / Z ξ = 1
    rw [← Finset.sum_div,← ContinuousMap.sum_apply]
    exact div_self (hp ξ).ne'
  refine ⟨⟨s,b,fun i ξ => div_nonneg (le_max_left _ _) (hp ξ).le,ht⟩,?_⟩
  intro u hu i ξ hi
  have hd' : dist (v i.val) (v ξ) < δ := by
    by_contra! hb
    exact hi (show max 0 (δ - dist (v i.val) (v ξ)) / Z ξ = 0 by
      rw [max_eq_left (sub_nonpos.mpr hb),zero_div])
  have hv' := (dist_le_pi_dist (v i.val) (v ξ) (⟨u,hu⟩ : ↥S)).trans hd'.le
  rwa [Real.dist_eq] at hv'

#print axioms exists_fine
end Mesh
end ADM.Slice.ContinuousMeter
