import GowdyArealCovariantPOVM
import GowdyArealHardy

/-! # Energy representation of the covariant two-channel time effect

On the full energy line a channel followed backwards and forwards is the
positive projection. The other sign contributes zero. Thus the actual
effect acts by the positive-energy compression at almost every scale. -/

noncomputable section
namespace ADM.Gowdy.ArealGap
open Filter History MeasureTheory ArealEnergy ArealFourier ArealHardy ArealCovariant
open ArealHilbert (mass_pos)
open ArealReadout (position position_ae)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem channel_restore_inner (σ : Bool) (x y : Packet E) :
    ⟪channel σ x,y⟫_ℂ = ⟪x,restore σ y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [channel_ae σ x,restore_ae σ y] with ℓ h₁ h₂
  rw [h₁,h₂]
  exact encode_decode_inner σ (mass_pos ℓ) _ _

theorem channel_restore_ae (σ : Bool) (x : Packet E) :
    ⇑(channel σ (restore σ x)) =ᵐ[volume] fun ℓ => pos (x ℓ) := by
  filter_upwards [channel_ae σ (restore σ x),restore_ae σ x] with ℓ h₁ h₂
  rw [h₁,h₂]
  apply Lp.ext
  exact (encode_decode_ae σ (mass_pos ℓ) (x ℓ)).trans
    (ArealWindow.event_ae measurableSet_Ioi (x ℓ)).symm

theorem channel_restore_other (σ : Bool) (x : Packet E) :
    channel σ (restore (!σ) x) = 0 := by
  apply Lp.ext
  filter_upwards [channel_ae σ (restore (!σ) x),restore_ae (!σ) x,
    Lp.coeFn_zero (Kin E) 2 (volume : Measure ℝ)] with ℓ h₁ h₂ h₃
  rw [h₁,h₂,h₃,Pi.zero_apply]
  exact encode_decode_other σ (mass_pos ℓ) _

theorem channel_restore_sum (σ : Bool) (y : Bool → Packet E) :
    channel σ (restore true (y true) + restore false (y false)) = channel σ (restore σ (y σ)) := by
  rw [map_add]
  cases σ
  · rw [show channel false (restore true (y true)) = 0 from
      channel_restore_other false (y true),zero_add]
  · rw [show channel true (restore false (y false)) = 0 from
      channel_restore_other true (y false),add_zero]

variable [CompleteSpace E] {S : Set ℝ}

theorem position_symm_ae (x : Packet E) :
    ⇑(position.symm x) =ᵐ[volume] fun ℓ => fourier (x ℓ) := by
  have h := position_ae (position.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h] with ℓ hℓ
  rw [hℓ,LinearIsometryEquiv.apply_symm_apply]

theorem part_eq (σ : Bool) (hS : MeasurableSet S) (x : Packet E) :
    part σ hS x = restore σ (position.symm (ArealNested.event hS (dial σ x))) := by
  apply ext_inner_left ℂ
  intro y
  rw [part_inner,ArealNested.event_inner,ArealNested.event_idem,← channel_restore_inner]
  change ⟪position (channel σ y),ArealNested.event hS (dial σ x)⟫_ℂ = _
  rw [← position.inner_map_map (channel σ y) (position.symm (ArealNested.event hS (dial σ x))),
    LinearIsometryEquiv.apply_symm_apply]

theorem channel_effect_ae (σ : Bool) (hS : MeasurableSet S) (x : Packet E) :
    ⇑(channel σ (effect hS x)) =ᵐ[volume] fun ℓ => compress hS (channel σ x ℓ) := by
  let y := fun s => position.symm (ArealNested.event hS (dial s x))
  have he : effect hS x = restore true (y true) + restore false (y false) := by
    rw [effect,ContinuousLinearMap.add_apply,part_eq,part_eq]
  rw [he,channel_restore_sum σ y]
  filter_upwards [channel_restore_ae σ (y σ),position_symm_ae (ArealNested.event hS (dial σ x)),
    ArealNested.event_ae hS (dial σ x),position_ae (channel σ x),channel_positive σ x]
    with ℓ h₁ h₂ h₃ h₄ h₅
  rw [h₁,compress_apply hS h₅,read_apply]
  change pos (position.symm (ArealNested.event hS (dial σ x)) ℓ) = _
  rw [h₂,h₃]
  change pos (fourier (ArealWindow.event hS (position (channel σ x) ℓ))) = _
  rw [h₄]

#print axioms channel_restore_inner
#print axioms channel_restore_ae
#print axioms channel_restore_other
#print axioms channel_restore_sum
#print axioms position_symm_ae
#print axioms part_eq
#print axioms channel_effect_ae

end ADM.Gowdy.ArealGap
