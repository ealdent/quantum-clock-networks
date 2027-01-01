import SliceWeylCompensateFlow

/-! # Strong continuity and the energy form of the compensated motion -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

open ContinuousLinearMap
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →ₗᵢ[ℂ] Space) (U : ℝ → Pair.Op E)
    (hL : ∀ t v, L (U t v) = flow t (L v))

include hL in
private theorem inherited [CompleteSpace E] : GroupLaw U where
  joint := by
    apply L.isometry.isEmbedding.continuous_iff.mpr
    have hi : Continuous (fun p : ℝ × E => (p.1,L p.2)) :=
      continuous_fst.prodMk (L.continuous.comp continuous_snd)
    have he : L ∘ (fun p : ℝ × E => U p.1 p.2) =
        (fun q : ℝ × Space => flow q.1 q.2) ∘ (fun p : ℝ × E => (p.1,L p.2)) :=
      funext fun p => hL p.1 p.2
    rw [he]
    exact flow_law.joint.comp hi
  zero := by
    apply ContinuousLinearMap.ext
    intro v
    apply L.injective
    rw [one_apply,hL,flow_law.zero,one_apply]
  add t s := by
    apply ContinuousLinearMap.ext
    intro v
    apply L.injective
    rw [mul_apply,hL,hL,hL,flow_law.add,mul_apply]
  inner t x y := by
    rw [← L.inner_map_map, hL, hL, flow_law.inner, L.inner_map_map]

include hL in
private theorem inherited_sum (v : ↥(GroupLaw.domain U)) :
    HasSum (fun μ => total μ * ‖incl (L v.val) μ‖^2) (⟪v.val,GroupLaw.energy U v⟫_ℂ).re := by
  have hd := ((L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
    0 (GroupLaw.domain_deriv v)
  have he : L ∘ (fun t => U t v.val) = (fun t => flow t (L v.val)) :=
    funext fun t => hL t v.val
  change HasDerivAt (L ∘ (fun t => U t v.val)) (L (GroupLaw.velocity U v)) 0 at hd
  rw [he] at hd
  let w : ↥(GroupLaw.domain flow) := ⟨L v.val,_,hd⟩
  have h : GroupLaw.energy flow w = L (GroupLaw.energy U v) := by
    rw [GroupLaw.energy_eq,GroupLaw.energy_eq,map_smul]
    exact congrArg (fun z : Space => Complex.I • z) ((GroupLaw.domain_deriv w).unique hd)
  have hs := flow_energy_sum w
  rwa [h,show w.val = L v.val from rfl,L.inner_map_map] at hs
end

theorem priced_law : GroupLaw (E:=↥Payload) pricedFlow :=
  inherited (E:=↥Payload) compensate pricedFlow compensate_flow


theorem priced_energy_sum (v : ↥(GroupLaw.domain (E:=↥Payload) pricedFlow)) :
    HasSum (fun μ => price μ * ‖incl (keep v.val) μ‖^2)
      (⟪v.val, GroupLaw.energy (E:=↥Payload) pricedFlow v⟫_ℂ).re := by
  have h := inherited_sum (E:=↥Payload) compensate pricedFlow compensate_flow v
  refine (Subtype.val_injective (p:=AxisFree) |>.hasSum_iff fun μ hm => ?_).mp ?_
  · dsimp only
    rw [payload_zero v.val (fun hh => hm ⟨⟨μ,hh⟩,rfl⟩),norm_zero]
    simp
  refine ((packOcc_injective.hasSum_iff (fun μ hm => ?_)).mpr h).congr_fun fun μ => ?_
  · dsimp only
    rw [compensate_zero v.val hm,norm_zero]
    simp
  rw [Function.comp_apply,Function.comp_apply,packOcc,dress_total,compensate_coeff _ μ.property]

theorem priced_lower : GroupLaw.Lower (E:=↥Payload) pricedFlow 0 := by
  intro v
  rw [zero_mul]
  exact (priced_energy_sum v).nonneg fun μ => mul_nonneg
    (add_nonneg (total_nonneg μ) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (sq_nonneg _)

#print axioms priced_law
#print axioms priced_energy_sum
#print axioms priced_lower
end ADM.Slice.Tidal.Fock
