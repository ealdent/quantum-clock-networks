import GowdyArealCovariantSeed
import GowdyVolumeUVCommBlock
import GowdyVolumeUVMeanLiftBase
import GowdyWeylSchur

/-! # Scalarity from the joint field and momentum commutant

The field acts through constant unitaries on the fibres. The outer Weyl
operators act on the scalar wavefunction. Compression to one unit fibre
vector detects a scalar by Weyl irreducibility. Fibre irreducibility then
gives the same scalar in all matrix elements between elementary tensors.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open MeasureTheory
open History (Kin)
open Product (Op)
open ArealFourier (tensor tensor_inner tensor_induction transport_W W_tensor lift_tensor)
open ArealCovariant (insertPulse)
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def momentum (v : E) (T : Kin E →L[ℂ] Kin E) : Weyl.H →L[ℂ] Weyl.H :=
  ((innerSL ℂ v).compLpL 2 volume).comp
    (T.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight v).compLpL 2 volume))

private theorem momentum_inner (v : E) (T : Kin E →L[ℂ] Kin E) (g f : Weyl.H) :
    ⟪g, momentum v T f⟫_ℂ = ⟪tensor g v, T (tensor f v)⟫_ℂ :=
  VolumeUVComm.tensor_coeff g v (T (tensor f v))

private theorem momentum_scalar (v : E) (T : Kin E →L[ℂ] Kin E)
    (hm : ∀ q p X, T (ArealFree.W q p X) = ArealFree.W q p (T X)) :
    ∃ c : ℂ, ∀ f, momentum v T f = c • f := by
  apply Weyl.schur_bounded
  intro q p f
  refine ext_inner_left ℂ fun z => ?_
  obtain ⟨g,rfl⟩ := (Weyl.W q p).surjective z
  rw [LinearIsometryEquiv.inner_map_map, momentum_inner, momentum_inner,
    ← W_tensor, ← W_tensor, hm, LinearIsometryEquiv.inner_map_map]

variable [CompleteSpace E] {ι : Type}

private def fibre (T : Kin E →L[ℂ] Kin E) (g f : Weyl.H) : E →L[ℂ] E :=
  (ContinuousLinearMap.adjoint (insertPulse g)).comp (T.comp (insertPulse f))

private theorem fibre_inner (T : Kin E →L[ℂ] Kin E) (g f : Weyl.H) (u x : E) :
    ⟪u, fibre T g f x⟫_ℂ = ⟪tensor g u, T (tensor f x)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (insertPulse g) u (T (tensor f x))

private theorem fibre_comm (W : ι → Op E) (T : Kin E →L[ℂ] Kin E)
    (hc : ∀ i X, T (constLift (W i) X) = constLift (W i) (T X)) (g f : Weyl.H)
    (i : ι) (x : E) : fibre T g f (W i x) = W i (fibre T g f x) := by
  refine ext_inner_left ℂ fun z => ?_
  obtain ⟨u,rfl⟩ := (W i).surjective z
  rw [LinearIsometryEquiv.inner_map_map, fibre_inner, fibre_inner,
    ← lift_tensor, ← lift_tensor, ← constLift_eq_lift, hc, LinearIsometryEquiv.inner_map_map]

/-- The two outer Weyl parameters suffice to test commutation with momentum operations. -/
theorem tensor_weyl_scalar (v : E) (hv : ‖v‖ = 1) (W : ι → Op E)
    (hs : ∀ A : E →L[ℂ] E, (∀ i x, A (W i x) = W i (A x)) → ∃ c : ℂ, ∀ x, A x = c • x)
    (T : Kin E →L[ℂ] Kin E)
    (hc : ∀ i X, T (constLift (W i) X) = constLift (W i) (T X))
    (hm : ∀ q p X, T (ArealFree.W q p X) = ArealFree.W q p (T X)) :
    ∃ c : ℂ, ∀ X, T X = c • X := by
  obtain ⟨c, hmomentum⟩ := momentum_scalar v T hm
  have ho : ⟪v,v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  refine ⟨c, tensor_induction (fun X => T X = c • X)
    (isClosed_eq T.continuous (continuous_const.smul continuous_id)) ?_ ?_⟩
  · intro X Y hX hY
    rw [map_add, hX, hY, smul_add]
  · intro f x
    apply VolumeUVComm.tensor_ext
    intro g u
    obtain ⟨z, hz⟩ := hs (fibre T g f) (fibre_comm W T hc g f)
    have hval := (fibre_inner T g f v v).trans (momentum_inner v T g f).symm
    rw [hz, hmomentum, inner_smul_right, inner_smul_right, ho, mul_one] at hval
    rw [← fibre_inner, hz, inner_smul_right, hval, inner_smul_right, tensor_inner, mul_assoc]

/-- Here transport acts on the wavefunction tensor factor alone. -/
theorem tensor_scalar (v : E) (hv : ‖v‖ = 1) (W : ι → Op E)
    (hs : ∀ A : E →L[ℂ] E, (∀ i x, A (W i x) = W i (A x)) → ∃ c : ℂ, ∀ x, A x = c • x)
    (T : Kin E →L[ℂ] Kin E)
    (hc : ∀ i X, T (constLift (W i) X) = constLift (W i) (T X))
    (hm : ∀ (U : Op Weyl.H) X, T (ArealFourier.transport U X) = ArealFourier.transport U (T X)) :
    ∃ c : ℂ, ∀ X, T X = c • X := by
  refine tensor_weyl_scalar v hv W hs T hc ?_
  intro q p X
  simpa only [transport_W] using hm (Weyl.W q p) X

#print axioms tensor_weyl_scalar
#print axioms tensor_scalar

end ADM.Gowdy.VolumeUVDirect
