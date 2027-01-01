import GowdyVolumeUVGlue
import GowdyVolumeUVCommBlock
import GowdyArealCovariantSeed
import GowdyVolumeLocalClosed
import GowdyWeylGaussian

/-! # Bounded scalar multipliers from fibre symmetry and momentum locality

Compressing to scalar packets leaves operators on the fibre, where the
commutant hypothesis applies. One scalar packet nonzero almost everywhere
then determines a single multiplier. Countability is only used for scalar
coefficients of pairs of sections, so the fibre need not be separable. -/

noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open MeasureTheory Filter
open History (Kin)
open Product (Op)
open ArealWindow (event)
open ArealCovariant (insertPulse)
open ArealFourier (tensor tensor_ae tensor_inner lift_tensor tensor_induction)
open VolumeUVComm (tensor_ext tensor_coeff)
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On almost every fibre the scalar of proportionality can be chosen
after the momentum, for this fixed pair of input histories. -/
theorem local_dependence (T : Kin E →L[ℂ] Kin E)
    (he : ∀ (S : Set ℝ) (hS : MeasurableSet S) X, T (event hS X) = event hS (T X))
    (X Y : Kin E) : ∀ᵐ k : ℝ, ∀ z : ℂ, X k = z • Y k → T X k = z • T Y k := by
  let s := TopologicalSpace.denseSeq ℂ
  have hd (z : ℂ) : ∀ᵐ k : ℝ, ‖T X k - z • T Y k‖ ≤ ‖T‖ * ‖X k - z • Y k‖ := by
    have hb := local_bound T he (X - z • Y)
    rw [map_sub, map_smul] at hb
    filter_upwards [hb, Lp.coeFn_sub (T X) (z • T Y), Lp.coeFn_smul z (T Y),
      Lp.coeFn_sub X (z • Y), Lp.coeFn_smul z Y] with k hk h₁ h₂ h₃ h₄
    rwa [h₁, h₃, Pi.sub_apply, Pi.sub_apply, h₂, h₄, Pi.smul_apply, Pi.smul_apply] at hk
  filter_upwards [ae_all_iff.mpr (fun n => hd (s n))] with k hk
  intro z hz
  have hb : ‖T X k - z • T Y k‖ ≤ ‖T‖ * ‖X k - z • Y k‖ := by
    refine (TopologicalSpace.denseRange_denseSeq ℂ).induction_on
      (p := fun r => ‖T X k - r • T Y k‖ ≤ ‖T‖ * ‖X k - r • Y k‖) z ?_ hk
    exact isClosed_le (continuous_const.sub (continuous_id.smul continuous_const)).norm
      (continuous_const.mul (continuous_const.sub (continuous_id.smul continuous_const)).norm)
  rw [hz, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb
  exact hb

private theorem multiplier_closed (T : Kin E →L[ℂ] Kin E) (c : ℝ → ℂ) :
    IsClosed {X : Kin E | ∀ᵐ k : ℝ, T X k = c k • X k} := by
  let B := ContinuousLinearMap.id ℂ E
  have h := VolumeLocalClosed.ae_closed_two (fun _ => B) (fun k => c k • B)
  exact h.preimage (T.continuous.prodMk continuous_id)

/-- If a single full-support scalar test has the same output envelope for
all input fibre vectors, locality fixes the multiplier on every input. -/
theorem multiplier_of_test (v : E) (hv : ‖v‖ = 1) (T : Kin E →L[ℂ] Kin E)
    (he : ∀ (S : Set ℝ) (hS : MeasurableSet S) X, T (event hS X) = event hS (T X))
    {f g : Weyl.H} (hf : ∀ᵐ k : ℝ, f k ≠ 0) (ht : ∀ x : E, T (tensor f x) = tensor g x) :
    StronglyMeasurable (fun k => g k / f k) ∧
      (∀ᵐ k : ℝ, ‖g k / f k‖ ≤ ‖T‖) ∧
      ∀ X : Kin E, ∀ᵐ k : ℝ, T X k = (g k / f k) • X k := by
  have hm : Measurable (fun k => g k / f k) :=
    (Lp.stronglyMeasurable g).measurable.div (Lp.stronglyMeasurable f).measurable
  refine ⟨hm.stronglyMeasurable, ?_, ?_⟩
  · filter_upwards [hf, local_bound T he (tensor f v), tensor_ae f v, tensor_ae g v]
      with k hk hb h₁ h₂
    rw [ht, h₁, h₂, norm_smul, norm_smul, hv, mul_one, mul_one] at hb
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hk)).mpr hb
  refine tensor_induction (fun X => ∀ᵐ k : ℝ, T X k = (g k / f k) • X k)
    (multiplier_closed T _) ?_ ?_
  · intro X Y hX hY
    rw [map_add]
    filter_upwards [hX, hY, Lp.coeFn_add (T X) (T Y), Lp.coeFn_add X Y]
      with k hx hy h₁ h₂
    rw [h₁, h₂, Pi.add_apply, Pi.add_apply, hx, hy, smul_add]
  intro h x
  filter_upwards [hf, local_dependence T he (tensor h x) (tensor f x),
    tensor_ae h x, tensor_ae f x, tensor_ae g x] with k hk hd hh hf' hg
  have hw : tensor h x k = (h k / f k) • tensor f x k := by
    rw [hh, hf', smul_smul, div_mul_cancel₀ _ hk]
  rw [hd _ hw, ht, hg, hh, smul_smul, smul_smul]
  congr 1
  ring

variable [CompleteSpace E] {ι : Type}

private def sectionBlock (T : Kin E →L[ℂ] Kin E) (g f : Weyl.H) : E →L[ℂ] E :=
  (ContinuousLinearMap.adjoint (insertPulse g)).comp (T.comp (insertPulse f))

private theorem sectionBlock_inner (T : Kin E →L[ℂ] Kin E) (g f : Weyl.H) (u x : E) :
    ⟪u, sectionBlock T g f x⟫_ℂ = ⟪tensor g u, T (tensor f x)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (insertPulse g) u (T (tensor f x))

/-- The scalar output of any one fibre vector of unit norm determines
the output of all fibre vectors on the same test packet. -/
theorem tensor_output (v : E) (hv : ‖v‖ = 1) (W : ι → Op E)
    (hs : ∀ A : E →L[ℂ] E, (∀ i x, A (W i x) = W i (A x)) → ∃ c : ℂ, ∀ x, A x = c • x)
    (T : Kin E →L[ℂ] Kin E)
    (hc : ∀ i X, T (constLift (W i) X) = constLift (W i) (T X))
    (f : Weyl.H) (x : E) :
    T (tensor f x) = tensor ((innerSL ℂ v).compLp (T (tensor f v))) x := by
  apply tensor_ext
  intro g u
  have hh (i : ι) (y : E) : sectionBlock T g f (W i y) = W i (sectionBlock T g f y) := by
    refine ext_inner_left ℂ fun z => ?_
    obtain ⟨w,rfl⟩ := (W i).surjective z
    rw [LinearIsometryEquiv.inner_map_map, sectionBlock_inner, sectionBlock_inner,
      ← lift_tensor, ← lift_tensor, ← constLift_eq_lift, hc, LinearIsometryEquiv.inner_map_map]
  obtain ⟨c, h⟩ := hs (sectionBlock T g f) hh
  have ho : ⟪v,v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hv]; simp
  rw [tensor_inner, tensor_coeff, ← sectionBlock_inner, ← sectionBlock_inner, h, h,
    inner_smul_right, inner_smul_right, ho, mul_one]

/-- The joint commutant of the constant irreducible fibre action and all
momentum projections consists of bounded scalar multipliers. -/
theorem tensor_multiplier (v : E) (hv : ‖v‖ = 1) (W : ι → Op E)
    (hs : ∀ A : E →L[ℂ] E, (∀ i x, A (W i x) = W i (A x)) → ∃ c : ℂ, ∀ x, A x = c • x)
    (T : Kin E →L[ℂ] Kin E)
    (hc : ∀ i X, T (constLift (W i) X) = constLift (W i) (T X))
    (he : ∀ (S : Set ℝ) (hS : MeasurableSet S) X, T (event hS X) = event hS (T X)) :
    ∃ c : ℝ → ℂ, StronglyMeasurable c ∧ (∀ᵐ k : ℝ, ‖c k‖ ≤ ‖T‖) ∧
      ∀ X : Kin E, ∀ᵐ k : ℝ, T X k = c k • X k :=
  ⟨_, multiplier_of_test v hv T he Weyl.vacuum_ne (tensor_output v hv W hs T hc Weyl.vacuum)⟩

#print axioms local_dependence
#print axioms multiplier_of_test
#print axioms tensor_output
#print axioms tensor_multiplier

end ADM.Gowdy.VolumeUVDirect
