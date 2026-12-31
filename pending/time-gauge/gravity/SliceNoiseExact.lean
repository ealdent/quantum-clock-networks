import SliceNoiseTravel

/-! # An exact dilation of a moving target pays in excess second moments -/
noncomputable section
namespace ADM.Slice
open Set MeasureTheory
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

universe u

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private def realAdj : Pair.Op F →L[ℝ] Pair.Op F where
  toFun := ContinuousLinearMap.adjoint
  map_add' _ _ := map_add _ _ _
  map_smul' r A := by
    change ContinuousLinearMap.adjoint (r • A) = r • ContinuousLinearMap.adjoint A
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),
      map_smulₛₗ,starRingEnd_apply,RCLike.star_def,RCLike.conj_ofReal]
  cont := ContinuousLinearMap.adjoint.continuous

theorem rate_selfAdjoint {r t s : ℝ} (hrt : r < t) (hs : s ∈ Icc r t)
    {Y : ℝ → Pair.Op F} {B : Pair.Op F}
    (hd : HasDerivAt Y B s) (hy : ∀ y ∈ Icc r t, IsSelfAdjoint (Y y)) :
    IsSelfAdjoint B := by
  have he : HasDerivWithinAt Y (realAdj B) (Icc r t) s :=
    (realAdj.hasFDerivAt.comp_hasDerivAt s hd).hasDerivWithinAt.congr
      (fun y h => (hy y h).symm) (hy s hs).symm
  have hu := uniqueDiffOn_Icc hrt s hs
  exact (he.derivWithin hu).symm.trans (hd.hasDerivWithinAt.derivWithin hu)
end

/-- The witness depends only on the target dynamics. Equality of the
compressed reading on this closed interval forces equality of its rate
at the witness, even when this is an endpoint. A separate identification
of the rate, and its self-adjointness, need not be postulated. -/
theorem travel_variance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Path E) {h C r t L : ℝ} {X₀ : Pair.Op E}
    (hh : 0 < h) (hx : IsSelfAdjoint X₀) (hC : 0 < C) (hc : ∀ z, ‖A.H z‖ ≤ C)
    (hL : 0 ≤ L) (hrt : r < t)
    (hm : L * |t-r| ≤ ‖view A h X₀ t - view A h X₀ r‖) :
    ∃ s ∈ Icc r t, ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] {G : Pair.Field F} {g : ℝ → X → Pair.Block F}
      {Y v : ℝ → Pair.Op F},
      (∀ᵐ y ∂volume.restrict (Ioo r t), Fits G g y (Y y)) →
      (∀ y ∈ Icc r t, HasDerivAt Y (v y) y) → ContinuousOn v (Icc r t) →
      (∀ y ∈ Icc r t, IsSelfAdjoint (Y y)) → ∀ J : E →ₗᵢ[ℂ] F,
      (∀ y ∈ Icc r t, compress J (Y y) = view A h X₀ y) →
      (L^2 / (2*C) * h)^2 ≤ 4 * ‖intrinsic J (Y s)‖ * ‖intrinsic J (v s)‖ := by
  obtain ⟨s,hs,hb⟩ := travel_witness A hh hx hC hc hL
    (abs_pos.mpr (sub_ne_zero.mpr hrt.ne')) hm
  rw [uIcc_of_le hrt.le] at hs
  refine ⟨s,hs,?_⟩
  intro F _ _ _ G g Y v hf hd hv hY J he
  have hV := rate_selfAdjoint hrt hs (hd s hs) hY
  obtain ⟨hD,hN⟩ := Fits.closedNoise (G:=G) (g:=g) hrt hf hd hv hs (hY s hs) hV J
  have hw : HasDerivWithinAt (view A h X₀) (compress J (v s)) (Icc r t) s :=
    hD.hasDerivWithinAt.congr (fun y hy => (he y hy).symm) (he s hs).symm
  have hu := uniqueDiffOn_Icc hrt s hs
  exact hN.cost (he s hs) ((hw.derivWithin hu).symm.trans
    ((view_deriv A h X₀ s).hasDerivWithinAt.derivWithin hu)) (by positivity) hb

#print axioms rate_selfAdjoint
#print axioms travel_variance
end ADM.Slice
