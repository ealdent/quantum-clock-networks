import SlicePenaltyBase

/-! # Matching on an arbitrary set, with only pointwise differentiability -/
noncomputable section
namespace ADM.Slice.Penalty
open Set Filter
open scoped Topology InnerProduct
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T κ M h t : ℝ} {R W : ℝ → Pair.Op E} {Y v : ℝ → Pair.Op F}
variable {G : Pair.Field F} {g : ℝ → X → Pair.Block F} {S : Set ℝ}
  {J : E →ₗᵢ[ℂ] F}

/-- Self-adjointness at the tested points determines a self-adjoint
derivative at any accumulation point where the full derivative exists. -/
theorem selfAdjoint_at {B : Pair.Op F} (ht : t ∈ S) (hu : UniqueDiffWithinAt ℝ S t)
    (hd : HasDerivAt Y B t) (hy : ∀ y ∈ S, IsSelfAdjoint (Y y)) :
    IsSelfAdjoint B := by
  let adj : Pair.Op F →L[ℝ] Pair.Op F :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := by
        intro r A
        change ContinuousLinearMap.adjoint (r • A) = r • ContinuousLinearMap.adjoint A
        rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),
          map_smulₛₗ,starRingEnd_apply,RCLike.star_def,RCLike.conj_ofReal]
      cont := ContinuousLinearMap.adjoint.continuous }
  have he : HasDerivWithinAt Y (adj B) S t :=
    (adj.hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt.congr
      (fun y h => (hy y h).symm) (hy t ht).symm
  exact (he.derivWithin hu).symm.trans (hd.hasDerivWithinAt.derivWithin hu)

theorem Floor.exactAt (q : Floor T κ M h R W) (ht : |t| ≤ T) (hs : t ∈ S)
    (hu : UniqueDiffWithinAt ℝ S t) {B : Pair.Op F}
    (hd : HasDerivAt Y B t) (hy : ∀ y ∈ S, IsSelfAdjoint (Y y))
    (hc : Commute (Y t) B) (he : ∀ y ∈ S, compress J (Y y) = R y) :
    compress J B = W t ∧ κ^2*h^2/4 ≤ ‖intrinsic J (Y t)‖ * ‖intrinsic J B‖ := by
  have hs' : HasDerivWithinAt R (compress J B) S t :=
    (compress_deriv J hd).hasDerivWithinAt.congr (fun y h => (he y h).symm) (he t hs).symm
  have hw := (hs'.derivWithin hu).symm.trans ((q.deriv t).hasDerivWithinAt.derivWithin hu)
  exact ⟨hw,q.exact ht (noise_bounds J (hy t hs) (selfAdjoint_at hs hu hd hy) hc) (he t hs) hw⟩

theorem isolated_countable (U : Set ℝ) :
    {s ∈ U | ¬UniqueDiffWithinAt ℝ U s}.Countable := by
  apply (countable_setOf_isolated_right_within (s:=U)).mono
  rintro s ⟨hs,hn⟩
  refine ⟨hs,?_⟩
  by_contra h
  apply hn
  rw [uniqueDiffWithinAt_iff_accPt,accPt_principal_iff_nhdsWithin]
  apply (neBot_iff.mpr h).mono
  apply nhdsWithin_mono
  rintro y ⟨hy,hy'⟩
  exact ⟨hy,ne_of_gt hy'⟩

/-- No interval, measurability, continuity of the derivative or prior
identification of the rate is required. The isometry stays fixed. -/
theorem Floor.sparse (q : Floor T κ M h R W) (hS : ∀ t ∈ S, |t| ≤ T)
    (hf : ∀ t ∈ S, Fits G g t (Y t)) (hd : ∀ t ∈ S, DifferentiableAt ℝ Y t)
    (hy : ∀ t ∈ S, IsSelfAdjoint (Y t)) (he : ∀ t ∈ S, compress J (Y t) = R t) :
    {t ∈ S | ¬(compress J (_root_.deriv Y t) = W t ∧
      κ^2*h^2/4 ≤ ‖intrinsic J (Y t)‖ * ‖intrinsic J (_root_.deriv Y t)‖)}.Countable := by
  apply ((isolated_countable S).union (Fits.countable G g Y (_root_.deriv Y))).mono
  rintro t ⟨hs,hn⟩
  by_cases hu : UniqueDiffWithinAt ℝ S t
  · right
    have ht := (hd t hs).hasDerivAt
    exact ⟨hf t hs,ht,fun hc => hn (q.exactAt (hS t hs) hs hu ht hy hc he)⟩
  · exact Or.inl ⟨hs,hu⟩

/-- Any attempted exact realization beating the variance floor at
every tested point is confined to at most countably many times. -/
theorem Floor.subcritical (q : Floor T κ M h R W) (hS : ∀ t ∈ S, |t| ≤ T)
    (hf : ∀ t ∈ S, Fits G g t (Y t)) (hd : ∀ t ∈ S, DifferentiableAt ℝ Y t)
    (hy : ∀ t ∈ S, IsSelfAdjoint (Y t)) (he : ∀ t ∈ S, compress J (Y t) = R t)
    (hc : ∀ t ∈ S, ‖intrinsic J (Y t)‖ * ‖intrinsic J (_root_.deriv Y t)‖ < κ^2*h^2/4) :
    S.Countable := by
  apply (q.sparse hS hf hd hy he).mono
  exact fun t ht => ⟨ht,fun hp => (hc t ht).not_ge hp.2⟩

#print axioms selfAdjoint_at
#print axioms Floor.exactAt
#print axioms Floor.sparse
#print axioms Floor.subcritical
end ADM.Slice.Penalty
