import GowdyArealFourierBase
import GowdyProductKernel

/-! # Scalar blocks of a unitary commuting with the lifted radiation algebra

Testing against two arbitrary scalar wavefunctions gives a bounded block on
the fibre. Its Schur scalar can be read at any one unit vector.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVComm
open History (Kin)
open Product (Op)
open ArealFourier (tensor tensor_ae tensor_inner tensor_norm lift_tensor tensor_induction)
open ArealFree (lift)
open Filter MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {W : I → Op E} {R : Op (Kin E)} {Ω : E}

private def insertLinear (f : Weyl.H) : E →ₗ[ℂ] Kin E where
  toFun v := tensor f v
  map_add' v w := by
    apply Lp.ext
    filter_upwards [tensor_ae f (v+w), tensor_ae f v, tensor_ae f w,
      Lp.coeFn_add (tensor f v) (tensor f w)] with k ha hv hw hab
    rw [ha,hab,Pi.add_apply,hv,hw,smul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [tensor_ae f (c • v), tensor_ae f v, Lp.coeFn_smul c (tensor f v)]
      with k ha hv hb
    rw [RingHom.id_apply,ha,hb,Pi.smul_apply,hv,smul_comm]

private def insert (f : Weyl.H) : E →L[ℂ] Kin E :=
  (insertLinear f).mkContinuous ‖f‖ (fun v => (tensor_norm f v).le)

/-- Testing against all elementary tensors suffices without a countable fibre basis. -/
theorem tensor_ext {x y : Kin E}
    (h : ∀ f : Weyl.H, ∀ v : E, ⟪tensor f v,x⟫_ℂ = ⟪tensor f v,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  intro z
  refine tensor_induction (fun w => ⟪w,x⟫_ℂ = ⟪w,y⟫_ℂ)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    ?_ h z
  intro u v hu hv
  rw [inner_add_left,inner_add_left,hu,hv]

theorem tensor_coeff (g : Weyl.H) (v : E) (x : Kin E) :
    ⟪g,(innerSL ℂ v).compLp x⟫_ℂ = ⟪tensor g v,x⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(innerSL ℂ v).coeFn_compLp' x,tensor_ae g v] with k ha hb
  rw [ha,hb,innerSL_apply,RCLike.inner_apply',inner_smul_left]

variable [CompleteSpace E]

private def block (R : Op (Kin E)) (g f : Weyl.H) : E →L[ℂ] E :=
  (ContinuousLinearMap.adjoint (insert g)).comp
    (R.toLinearIsometry.toContinuousLinearMap.comp (insert f))

private theorem inner_block (R : Op (Kin E)) (g f : Weyl.H) (v w : E) :
    ⟪v,block R g f w⟫_ℂ = ⟪tensor g v,R (tensor f w)⟫_ℂ := by
  have he (a : Weyl.H) (u : E) : insert a u = tensor a u := rfl
  rw [block, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, he, he]
  rfl

private theorem block_commutes (g f : Weyl.H)
    (hc : ∀ i x, R (lift (W i) x) = lift (W i) (R x)) (i : I) (v : E) :
    block R g f (W i v) = W i (block R g f v) := by
  refine ext_inner_left ℂ fun z => ?_
  obtain ⟨u,rfl⟩ := (W i).surjective z
  rw [(W i).inner_map_map, inner_block, inner_block, ← lift_tensor, ← lift_tensor,
    hc, LinearIsometryEquiv.inner_map_map]

/-- The scalar output wavefunction is independent of the input fibre vector. -/
theorem tensor_all (hSchur : ∀ A : E →L[ℂ] E, (∀ i x, A (W i x) = W i (A x)) → ∃ z : ℂ, ∀ x, A x = z • x)
    (hc : ∀ i x, R (lift (W i) x) = lift (W i) (R x)) (hΩ : ‖Ω‖ = 1)
    (f : Weyl.H) (v : E) :
    R (tensor f v) = tensor ((innerSL ℂ Ω).compLp (R (tensor f Ω))) v := by
  apply tensor_ext
  intro g u
  obtain ⟨z,hz⟩ := hSchur (block R g f) (block_commutes g f hc)
  have ho : ⟪Ω,Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hΩ]; simp
  rw [tensor_inner, tensor_coeff, ← inner_block, ← inner_block, hz, hz,
    inner_smul_right, inner_smul_right, ho, mul_one]

theorem tensor_exists (hSchur : ∀ A : E →L[ℂ] E, (∀ i x, A (W i x) = W i (A x)) → ∃ z : ℂ, ∀ x, A x = z • x)
    (hc : ∀ i x, R (lift (W i) x) = lift (W i) (R x)) (hΩ : ‖Ω‖ = 1)
    (f : Weyl.H) : ∃ g : Weyl.H, ∀ v : E, R (tensor f v) = tensor g v :=
  ⟨_,tensor_all hSchur hc hΩ f⟩

#print axioms tensor_ext
#print axioms tensor_coeff
#print axioms tensor_all
#print axioms tensor_exists
end ADM.Gowdy.VolumeUVComm
