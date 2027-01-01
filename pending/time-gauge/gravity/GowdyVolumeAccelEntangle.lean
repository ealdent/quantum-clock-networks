import GowdyVolumeAccelUncertainty
import GowdyVolumePhysical

/-! # A measured slowdown forces growth of entanglement

For a regular product preparation, the loss of velocity gives a lower
bound for the instantaneous growth of the distance to product states.
The scalar geometric phase is included.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealFourier (tensor)

variable {A : Model E} {a l r : ℝ} {u : E} {f g : Weyl.H}

theorem loss_spread (S : Expansion A) (hn : mean (numerator A a) u < 0) :
    0 < spread A a u := by
  have h := (neg_pos.mpr hn).trans_le (acceleration_loss S a u)
  by_contra! he
  exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)

theorem loss_nonscalar (S : Expansion A) (hn : mean (numerator A a) u < 0) :
    ∀ c : ℂ, A.C a u ≠ c • u := by
  intro c hc
  have hu : u ≠ 0 := by rintro rfl; simp [mean] at hn
  have h := loss_spread S hn
  rw [spread,hc,reject,inner_smul_right,mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hu),
    sub_self,norm_zero] at h
  exact h.false

theorem loss_rate (S : Expansion A) (hn : mean (numerator A a) u < 0) (hf : f ≠ 0) :
    Rate f a (spread A a u) (fun t => (history A).U a t (tensor f u)) := by
  have hu : u ≠ 0 := by rintro rfl; simp [mean] at hn
  refine rate A a hf hu (loss_nonscalar S hn) ?_
  intro t
  filter_upwards [VolumePhysical.linear_phase A a t (tensor f u)] with k hk
  exact ⟨_,Weyl.phase_norm _,hk⟩

theorem loss_entangles (S : Expansion A) (hn : mean (numerator A a) u < 0) (hf : f ≠ 0) :
    ∀ᶠ t in 𝓝[≠] a, ¬ VolumeRotor.Product ((history A).U a t (tensor f u)) := by
  have hu : u ≠ 0 := by rintro rfl; simp [mean] at hn
  filter_upwards [entangled_phase A a hf hu (loss_nonscalar S hn)] with t ht
  exact ht (fun k => Weyl.phase ((3:ℝ)/4*(t-a)*k)) _
    (Eventually.of_forall fun _ => Weyl.phase_norm _) (VolumePhysical.linear_phase A a t _)

theorem observed_loss (S : Expansion A) (h : Prepared l r f g)
    (hn : deriv (deriv (clock A a (tensor f u))) a < 0) :
    mean (numerator A a) u < 0 := by
  rw [prepared_rate S h] at hn
  by_contra! he
  exact hn.not_ge (mul_nonneg (sq_nonneg _) he)

theorem slowdown_rate (S : Expansion A) (h : Prepared l r f g)
    (hn : deriv (deriv (clock A a (tensor f u))) a < 0) :
    ∃ v : ℝ, 0 < v ∧
      Tendsto (fun b => separation ((history A).U a b (tensor f u)) / |b-a|) (𝓝[≠] a) (𝓝 v) ∧
      ‖reject f g‖ * (-deriv (deriv (clock A a (tensor f u))) a) ≤
        (2 * ‖g‖^2 * ‖reject u (A.P a u)‖) * v := by
  have hf := norm_ne_zero_iff.mp (h.norm_one.trans_ne one_ne_zero)
  have hh := observed_loss S h hn
  have hp := norm_pos_iff.mpr (reject_ne (h.reciprocal.independent hf))
  refine ⟨_,mul_pos hp (loss_spread S hh),(loss_rate S hh hf).1 g h.reciprocal,?_⟩
  rw [prepared_rate S h,spread,← mul_neg]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (acceleration_loss S a u) (sq_nonneg ‖g‖)) hp.le).trans_eq (by ring)


#print axioms loss_spread
#print axioms loss_nonscalar
#print axioms loss_rate
#print axioms loss_entangles
#print axioms observed_loss
#print axioms slowdown_rate
end ADM.Gowdy.VolumeAccel
