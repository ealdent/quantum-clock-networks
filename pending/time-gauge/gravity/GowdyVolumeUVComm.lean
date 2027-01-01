import GowdyVolumeUVCommBlock
import GowdyVolumeLocalClosed

/-! # Extending a vacuum multiplier to every input

A pointwise multiplier identity defines a closed relation on the two
Hilbert-valued L² sections. This permits a density argument without a
common exceptional set over all input vectors.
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
variable {L : ℝ → ℂ}

private theorem closed (R : Op (Kin E)) (L : ℝ → ℂ) :
    IsClosed {x : Kin E | ∀ᵐ k : ℝ, R x k = L k • x k} := by
  let B := ContinuousLinearMap.id ℂ E
  have h := VolumeLocalClosed.ae_closed_two (fun _ => B) (fun k => L k • B)
  exact h.preimage (R.continuous.prodMk continuous_id)

/-- A multiplier on elementary tensors acts by the same rule on arbitrary sections. -/
theorem extend_tensors
    (hL : ∀ f : Weyl.H, ∀ v : E, ∀ᵐ k : ℝ, R (tensor f v) k = L k • tensor f v k)
    (x : Kin E) : ∀ᵐ k : ℝ, R x k = L k • x k := by
  refine tensor_induction (fun y => ∀ᵐ k : ℝ, R y k = L k • y k)
    (closed R L) ?_ hL x
  intro y z hy hz
  rw [map_add]
  filter_upwards [hy,hz,Lp.coeFn_add (R y) (R z),Lp.coeFn_add y z] with k ha hb hc hd
  rw [hc,hd,Pi.add_apply,Pi.add_apply,ha,hb,smul_add]

variable [CompleteSpace E]

/-- Only the vacuum section is needed to specify the scalar multiplier. -/
theorem extend (hSchur : ∀ A : E →L[ℂ] E, (∀ i x, A (W i x) = W i (A x)) → ∃ z : ℂ, ∀ x, A x = z • x)
    (hc : ∀ i x, R (lift (W i) x) = lift (W i) (R x)) (hΩ : ‖Ω‖ = 1)
    (hL : ∀ f : Weyl.H, ∀ᵐ k : ℝ, R (tensor f Ω) k = L k • tensor f Ω k)
    (x : Kin E) : ∀ᵐ k : ℝ, R x k = L k • x k := by
  refine extend_tensors ?_ x
  intro f v
  obtain ⟨g,hg⟩ := tensor_exists hSchur hc hΩ f
  have ho := hL f
  rw [hg] at ho ⊢
  filter_upwards [ho,tensor_ae g Ω,tensor_ae f Ω,tensor_ae g v,tensor_ae f v]
    with k hk hgΩ hfΩ hgv hfv
  rw [hgΩ,hfΩ,smul_smul] at hk
  have he : g k = L k * f k :=
    smul_left_injective ℂ (norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)) hk
  rw [hgv,hfv,smul_smul,he]

#print axioms extend_tensors
#print axioms extend
end ADM.Gowdy.VolumeUVComm
