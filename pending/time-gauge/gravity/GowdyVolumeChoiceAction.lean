import GowdyVolumeChoicePacket

/-! # Inferring asymptotically equal actions from agreement of the gravity readings -/
noncomputable section
namespace ADM.Gowdy.VolumeChoice
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape VolumeSubtract
open VolumeTight VolumeCrossing
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)} {a b : ℝ}
  (d e : ∀ i, Cut (A i))

theorem readings_iff (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hk : ScaleTight u X)
    (hp : Localized u (fun i => (d i).model) X b) :
    (∀ c : ℝ, Tendsto (fun i => below (e i).model (X i) b c - below (d i).model (X i) b c)
      u (𝓝 0)) ↔ Tendsto (actionDiff d e b) u (𝓝 0) := by
  have hx : ∀ᶠ i in u, ‖packet d b X i‖ = 1 := by simpa only [packet_norm] using hn
  simp only [relative_mass d e b]
  exact VolumeDetectLaw.law_iff hx ((localized_iff b).mp hp)
    ((preserved_scale (fun i => (d i).model) b).mpr hk)

theorem uniform (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hp : Localized u (fun i => (d i).model) X b)
    (ht : Tendsto (actionDiff d e b) u (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ c : ℝ,
      |below (e i).model (X i) b c - below (d i).model (X i) b c| < ε := by
  have hx : ∀ᶠ i in u, ‖packet d b X i‖ ≤ 1 := by simpa only [packet_norm] using hn
  simp only [relative_mass d e b]
  exact VolumeDetectLaw.uniform hx ((localized_iff b).mp hp) ht hε

theorem states (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hp : Localized u (fun i => (d i).model) X b)
    (ht : Tendsto (actionDiff d e b) u (𝓝 0)) :
    Tendsto (fun i => ‖packet e b X i - packet d b X i‖) u (𝓝 0) := by
  have hx : ∀ᶠ i in u, ‖packet d b X i‖ ≤ 1 := by simpa only [packet_norm] using hn
  simp only [change_packet d e b]
  exact VolumeDetect.vanishing hx ((localized_iff b).mp hp) ht

#print axioms readings_iff
#print axioms uniform
#print axioms states

end ADM.Gowdy.VolumeChoice
