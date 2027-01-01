import GowdyArealGapPrepare

/-! # Equality of the operator norm of the defect with its single-channel norm

Every sign and scale satisfies the same operator norm bound. Conversely a
normalized scale envelope realizes every positive-energy test as a packet.
These two comparisons give equality for every Borel event. -/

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

theorem norm_le_of_channels {D : Packet E →L[ℂ] Packet E} {A : Kin E →L[ℂ] Kin E}
    (h : ∀ (σ : Bool) (x : Packet E), ⇑(channel σ (D x)) =ᵐ[volume]
      fun ℓ => A (channel σ x ℓ)) : ‖D‖ ≤ ‖A‖ := by
  refine D.opNorm_le_bound (norm_nonneg A) ?_
  intro x
  have hs (σ : Bool) : ‖channel σ (D x)‖ ≤ ‖A‖ * ‖channel σ x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h σ x] with ℓ hℓ
    rw [hℓ]
    exact A.le_opNorm _
  rw [← sq_le_sq₀ (norm_nonneg (D x)) (mul_nonneg (norm_nonneg A) (norm_nonneg x)),
    mul_pow,← channel_norm,← channel_norm x,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hs true) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hs false) _)

theorem norm_le_of_prepare {D : Packet E →L[ℂ] Packet E} {A : Kin E →L[ℂ] Kin E}
    (h : ∀ (g : Bool → Weyl.H) (y : Kin E), D (prepare g y) = prepare g (A y))
    (hp : ∀ y, pos (A y) = A y) : ‖A‖ ≤ ‖D‖ := by
  let g : Bool → Weyl.H := fun σ => if σ then packet (1 : ℂ) else 0
  have hg : ‖g true‖^2 + ‖g false‖^2 = 1 := by simp [g,packet_norm]
  refine A.opNorm_le_bound (norm_nonneg D) ?_
  intro y
  have hb := D.le_opNorm (prepare g y)
  rw [h,prepare_norm hg,hp,prepare_norm hg] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (ArealWindow.event_le (measurableSet_Ioi (a := (0:ℝ))) y) (norm_nonneg D))

variable [CompleteSpace E] {S : Set ℝ}

theorem channel_defect_ae (σ : Bool) (hS : MeasurableSet S) (x : Packet E) :
    ⇑(channel σ (effect hS x - effect hS (effect hS x))) =ᵐ[volume] fun ℓ =>
      compress hS (channel σ x ℓ) - compress hS (compress hS (channel σ x ℓ)) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (channel σ (effect hS x)) (channel σ (effect hS (effect hS x))),
    channel_effect_ae σ hS x,channel_effect_ae σ hS (effect hS x)] with ℓ h₁ h₂ h₃
  rw [h₁,Pi.sub_apply,h₃,h₂]

theorem effect_norm_eq (hS : MeasurableSet S) :
    ‖effect (E := E) hS‖ = ‖compress (E := E) hS‖ :=
  le_antisymm (norm_le_of_channels (fun σ => channel_effect_ae σ hS))
    (norm_le_of_prepare (effect_prepare hS) (fun y => pos_eq (compress_positive _ y)))

theorem defect_norm_eq (hS : MeasurableSet S) :
    ‖effect (E := E) hS - (effect hS).comp (effect hS)‖ =
      ‖compress (E := E) hS - (compress hS).comp (compress hS)‖ := by
  apply le_antisymm
  · apply norm_le_of_channels
    exact fun σ x => channel_defect_ae σ hS x
  · apply norm_le_of_prepare
    · exact effect_defect_prepare hS
    · intro y
      change pos (compress hS y - compress hS (compress hS y)) = _
      rw [map_sub,pos_eq (compress_positive _ y),pos_eq (compress_positive _ (compress hS y))]
      rfl

#print axioms norm_le_of_channels
#print axioms norm_le_of_prepare
#print axioms channel_defect_ae
#print axioms effect_norm_eq
#print axioms defect_norm_eq

end ADM.Gowdy.ArealGap
