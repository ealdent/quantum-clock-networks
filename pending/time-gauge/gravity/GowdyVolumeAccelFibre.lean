import GowdyVolumeAccelPulse
import GowdyVolumeAccelPacket
import GowdyVolumeRotorProduct

/-! # Same physical preparation for either sign of the signed-scale momentum

The preparation is reused at any chosen initial time. The sign asserted
is for the acceleration at preparation, while the lower bound holds along
the entire trajectory.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier

variable {A : Model E} {s : ℝ}

theorem fibre_sign (S : Expansion A) {u : E} {a k : ℝ} (hk : k ≠ 0)
    (hu : 0 < s * mean (numerator A a) u) :
    0 < s * deriv (velocity A k a u) a := by
  rw [(velocity_derivative A k a a u (S.derivative a).differentiableAt).deriv,
    VolumeProp.self,← mul_div_assoc]
  exact div_pos hu (sq_pos_of_ne_zero hk)

theorem packet_initial (A : Model E) (a : ℝ) (g : Weyl.H) (u : E) :
    packetAcceleration A a (tensor g u) a = ‖g‖^2 * mean (numerator A a) u := by
  rw [packetAcceleration,(history A).self,mean,mean,VolumeFlow.lift_tensor,tensor_inner,
    inner_self_eq_norm_sq_to_K]
  change (((‖g‖ : ℂ)^2) * _).re = _
  rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem packet_sign (S : Expansion A) {u : E} {a : ℝ}
    (hu : 0 < s * mean (numerator A a) u) {g : Weyl.H} (hg : g ≠ 0) (x : Kin E) :
    0 < s * deriv (packetVelocity A a x (tensor g u)) a := by
  rw [(packet_derivative S a a _ _).deriv,packet_initial,mul_left_comm]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)) hu

theorem reciprocal_ne {f g : Weyl.H} (hf : ‖f‖ = 1) (h : Reciprocal f g) : g ≠ 0 := by
  simpa using h.independent (norm_ne_zero_iff.mp (hf.symm ▸ one_ne_zero)) 0

theorem signed_states (S : Expansion A) (hs : Signed A s) :
    ∃ u : E, ‖u‖ = 1 ∧
      (∀ a k : ℝ, k ≠ 0 → 0 < s * deriv (velocity A k a u) a ∧
        ∀ b, 3/4 ≤ velocity A k a u b) ∧
      ∀ f g : Weyl.H, ‖f‖ = 1 → Reciprocal f g →
        ‖tensor f u‖ = 1 ∧ TimesK (tensor g u) (tensor f u) ∧
        ∀ a, 0 < s * deriv (packetVelocity A a (tensor f u) (tensor g u)) a ∧
          ∀ b, 3/4 ≤ packetVelocity A a (tensor f u) (tensor g u) b := by
  obtain ⟨u,hu,hu'⟩ := hs
  refine ⟨u,hu,fun a k hk => ⟨fibre_sign S hk (hu' a),fun b => ?_⟩,?_⟩
  · simpa only [hu,one_pow,mul_one] using velocity_lower A k a b u
  intro f g hf h
  have hn : ‖tensor f u‖ = 1 := by rw [tensor_norm,hf,hu,mul_one]
  refine ⟨hn,h.tensor_eq u,fun a =>
    ⟨packet_sign S (hu' a) (reciprocal_ne hf h) _,fun b => ?_⟩⟩
  simpa only [hn,one_pow,mul_one] using packet_lower A a b (tensor f u) (tensor g u)


#print axioms fibre_sign
#print axioms packet_initial
#print axioms packet_sign
#print axioms reciprocal_ne
#print axioms signed_states
end ADM.Gowdy.VolumeAccel
