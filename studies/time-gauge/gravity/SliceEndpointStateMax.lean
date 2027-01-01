import SliceEndpointStateTilt

/-! # Maximization on compact families stable under operator tilts -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The class of normalized states is closed under compression and
renormalization by a self-adjoint element with nonzero second moment. -/
structure Stable (A : Subalgebra ℝ (Op E)) (K : Set (Op E → ℝ)) : Prop where
  compact : IsCompact K
  nonempty : K.Nonempty
  state : ∀ φ ∈ K, State φ
  tilt : ∀ φ ∈ K, ∀ W ∈ A, 0 < φ (W*W) → State.tilt φ W ∈ K

namespace Stable
variable {A : Subalgebra ℝ (Op E)} {K : Set (Op E → ℝ)}
  (ha : ∀ U ∈ A, IsSelfAdjoint U) (hs : Stable A K)
  {φ : Op E → ℝ} {U : Op E}
include ha hs

/-- The observable has zero variance at a maximizing state. Testing all shifts r I + U produces
a polynomial inequality with zero quadratic term. -/
theorem variance (hu : U ∈ A) (hφ : φ ∈ K) (hmax : ∀ ψ ∈ K, ψ U ≤ φ U) :
    φ (U*U) = φ U * φ U := by
  have h := hs.state _ hφ
  have hle (W) (hw : W ∈ A) : φ (W*U*W) ≤ φ U * φ (W*W) := by
    have hsq := h.square W
    rw [show star W = W from ha W hw] at hsq
    rcases hsq.eq_or_lt with hz | hz
    · rw [h.sandwich_zero (ha W hw) hz.symm,hz.symm,mul_zero]
    · exact (div_le_iff₀ hz).mp (hmax _ (hs.tilt _ hφ W hw hz))
  have hq (r : ℝ) : 0 ≤ (0:ℝ)*(r*r) + 2*(φ U * φ U - φ (U*U))*r +
      (φ U * φ (U*U) - φ (U*U*U)) := by
    refine (sub_nonneg.mpr (hle (r • (1:Op E) + U)
      (A.add_mem (A.smul_mem A.one_mem r) hu))).trans_eq ?_
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,h.add,h.smul,h.one]
    ring
  have hz := discrim_le_zero hq
  rw [discrim] at hz
  nlinarith only [hz,sq_nonneg (φ U * φ U - φ (U*U))]

/-- The maximizing slice is itself stable, since the test U commutes
with all tilts in A and factors out of their matrix elements. -/
theorem maximizers (hu : U ∈ A) :
    ∃ α : ℝ, Stable A {φ ∈ K | φ U = α} ∧ ∀ ψ ∈ K, ψ U ≤ α := by
  obtain ⟨φ,hφ,hmax⟩ := hs.compact.exists_isMaxOn hs.nonempty
    (continuous_apply U).continuousOn
  refine ⟨φ U,⟨?_,⟨φ,hφ,rfl⟩,fun ψ hψ => hs.state _ hψ.1,?_⟩,
    fun ψ hψ => hmax hψ⟩
  · exact hs.compact.inter_right (isClosed_eq (continuous_apply _) continuous_const)
  · intro ψ hψ W hw hz
    have hcomm : W*U = U*W := by
      have he : star (U*W) = U*W := ha _ (A.mul_mem hu hw)
      rwa [star_mul,show star W = W from ha W hw,show star U = U from ha U hu] at he
    have hv := variance ha hs hu hψ.1 (fun χ hχ => hψ.2.symm ▸ hmax hχ)
    have hm := ((hs.state ψ hψ.1).factors (ha _ hu) hv (W*W)).1
    refine ⟨hs.tilt _ hψ.1 W hw hz,?_⟩
    rw [State.tilt,hcomm,mul_assoc,hm,mul_div_cancel_right₀ _ hz.ne',hψ.2]

omit ha [CompleteSpace E] in
theorem minimal : ∃ M ⊆ K, Stable A M ∧
    ∀ J ⊆ M, Stable A J → M ⊆ J := by
  let S : Set (Set (Op E → ℝ)) := {J | J ⊆ K ∧ Stable A J}
  suffices ∃ J, Minimal (· ∈ S) J by
    obtain ⟨J,hj⟩ := this
    exact ⟨J,hj.prop.1,hj.prop.2,fun I hi hb => hj.le_of_le ⟨hi.trans hj.prop.1,hb⟩ hi⟩
  refine zorn_superset _ (fun F hFS hF => ?_)
  rcases F.eq_empty_or_nonempty with rfl | hf
  · exact ⟨K,⟨Subset.rfl,hs⟩,fun _ => False.elim⟩
  have hc := isClosed_sInter (s:=F) (fun J hj => (hFS hj).2.compact.isClosed)
  have hk : ⋂₀ F ⊆ K := (sInter_subset_of_mem hf.some_mem).trans (hFS hf.some_mem).1
  refine ⟨⋂₀ F,⟨hk,hs.compact.of_isClosed_subset hc hk,?_,
    fun ψ hψ => hs.state _ (hk hψ),?_⟩,fun J hJ => sInter_subset_of_mem hJ⟩
  · haveI : Nonempty (↥F) := hf.to_subtype
    rw [sInter_eq_iInter]
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun t u => ?_)
      (fun t => (hFS t.mem).2.nonempty) (fun t => (hFS t.mem).2.compact)
      (fun t => (hFS t.mem).2.compact.isClosed)
    obtain htu | hut := hF.total t.mem u.mem
    exacts [⟨t,Subset.rfl,htu⟩,⟨u,hut,Subset.rfl⟩]
  · intro ψ hψ W hw hz
    exact mem_sInter.mpr fun J hJ =>
      (hFS hJ).2.tilt _ (mem_sInter.mp hψ _ hJ) W hw hz

#print axioms variance
#print axioms maximizers
#print axioms minimal
end Stable
end ADM.Slice.Endpoint
