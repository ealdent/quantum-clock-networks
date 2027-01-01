import GowdyVolumeUVPacketImage

/-! # One additional probability per interval fixes the propagator on every ray -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History (Kin shift shift_ae)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open ArealWindow (law)
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Weyl (vacuum prefactor)
open Product (Op)

open Rigidity (Forecast)
open History (Dynamics)
variable {D E : Dynamics State} {τ : ℝ → ℝ} {a b : ℝ}

/-- Prepare for a known reference output. This input depends on the reference
propagation and the two endpoints, never on the candidate. -/
def prepare (D : Dynamics State) (a b : ℝ) : State := D.U b a packet

theorem prepare_norm (D : Dynamics State) (a b : ℝ) : ‖prepare D a b‖ = 1 :=
  ((D.U b a).norm_map _).trans packet_norm

theorem prepare_ref (D : Dynamics State) (a b : ℝ) :
    D.U a b (prepare D a b) = packet := by rw [prepare,D.comp,D.self]

theorem volume_bound (hu : Propagates D.U) (hv : Propagates E.U) (a b : ℝ) :
    1 - ‖⟪packet,E.U a b (prepare D a b)⟫_ℂ‖^2 ≤
      2 * (accept packet - accept (E.U a b (prepare D a b))) := by
  obtain ⟨c,hc,hr⟩ := phase_error hu hv a b
  obtain ⟨f,he,_,hf⟩ := packet_image ((D.U b a).trans (E.U a b)) hc (hr packet)
  change E.U a b (prepare D a b) = tensor f Ω at he
  rw [he,packet,ArealFourier.tensor_inner,inner_self_eq_norm_sq_to_K,vacuum_unit,
    RCLike.ofReal_one,one_pow,mul_one,accept_tensor,accept_tensor]
  exact loss_le hf

def Projective (D E : Dynamics State) (a b : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : State, E.U a b x = z • D.U a b x

theorem volume_unique (hu : Propagates D.U) (hv : Propagates E.U)
    (ht : accept (E.U a b (prepare D a b)) = accept packet) :
    Projective D E a b := by
  obtain ⟨c,hc,hr⟩ := phase_error hu hv a b
  obtain ⟨f,he,hf,hn⟩ := packet_image ((D.U b a).trans (E.U a b)) hc (hr packet)
  change E.U a b (prepare D a b) = tensor f Ω at he
  rw [he,packet,accept_tensor,accept_tensor] at ht
  obtain ⟨z,hz,hzf⟩ := equality hn ht
  have hc' : ∀ᵐ k : ℝ, c k = z := by
    rw [hzf] at hf
    filter_upwards [hf,Lp.coeFn_smul z vacuum,Weyl.vacuum_ne] with k h1 h2 hk
    rw [h2,Pi.smul_apply,smul_eq_mul] at h1
    exact mul_right_cancel₀ hk h1.symm
  refine ⟨z,hz,fun x => ?_⟩
  apply Lp.ext
  have he' := hr (D.U a b x)
  rw [D.comp,D.self] at he'
  filter_upwards [he',hc',Lp.coeFn_smul z (D.U a b x)] with k h1 h2 h3
  rw [h1,h2,h3,Pi.smul_apply]

#print axioms prepare_norm
#print axioms prepare_ref
#print axioms volume_bound
#print axioms volume_unique

end ADM.Gowdy.VolumeUV.GeometryTest
