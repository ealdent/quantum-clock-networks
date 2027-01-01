import GowdyArealWindow
import GowdyArealSumUnitary

/-! # Position projections on the inner coordinate of a direct integral

The outer coordinate ℓ labels scales. The event acts on the inner real
coordinate q at each scale. All statements use iterated almost-everywhere
identities, so no joint representative of the L² classes is needed. -/

noncomputable section
namespace ADM.Gowdy.ArealNested
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

/-- The same inner-coordinate event at every scale. -/
def event (hS : MeasurableSet S) : Kin (Kin E) →L[ℂ] Kin (Kin E) :=
  ArealSum.contract (E := Kin E) (fun _ => ArealWindow.event (E := E) hS)
    ((ArealWindow.event hS).continuous.comp continuous_snd)
    (fun _ => ArealWindow.event_le hS)

theorem event_ae (hS : MeasurableSet S) (x : Kin (Kin E)) :
    ⇑(event hS x) =ᵐ[volume] fun ℓ => ArealWindow.event hS (x ℓ) := by
  unfold event
  exact ArealSum.contract_ae (E := Kin E) (fun _ => ArealWindow.event (E := E) hS) _ _ x

theorem event_ae_ae (hS : MeasurableSet S) (x : Kin (Kin E)) :
    ∀ᵐ ℓ : ℝ, ⇑(event hS x ℓ) =ᵐ[volume] S.indicator ⇑(x ℓ) := by
  filter_upwards [event_ae hS x] with ℓ h
  rw [h]
  exact ArealWindow.event_ae hS _

theorem event_translate (hS : MeasurableSet S) (a : ℝ) {x y : Kin (Kin E)}
    (h : ∀ᵐ ℓ : ℝ, ∀ᵐ q : ℝ, ‖y ℓ q‖ = ‖x ℓ (q-a)‖) :
    ‖event hS y‖ =
      ‖event (hS.preimage (show Measurable (fun q : ℝ => q+a) from
        (continuous_id.add continuous_const).measurable)) x‖ := by
  have hT : MeasurableSet ((fun q : ℝ => q+a) ⁻¹' S) :=
    hS.preimage (continuous_id.add continuous_const).measurable
  have hn : ∀ᵐ ℓ : ℝ, ‖event hS y ℓ‖ = ‖event hT x ℓ‖ := by
    filter_upwards [event_ae hS y,event_ae hT x,h] with ℓ hy hx hℓ
    rw [hy,hx]
    exact ArealWindow.event_translate hS a hℓ
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ hp => hp.le)))
    (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ hp => hp.ge)))

#print axioms event
#print axioms event_ae
#print axioms event_ae_ae
#print axioms event_translate

end ADM.Gowdy.ArealNested
