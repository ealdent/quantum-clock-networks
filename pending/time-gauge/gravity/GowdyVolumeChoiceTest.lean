import GowdyVolumeChoiceAction

/-! # Finitely many tests separate every rival action at a given accuracy -/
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

/-- One finite set of thresholds, independent of the alternate cut and,
eventually, of the regulator. Only the reference readings must be tight. -/
theorem finite_readings (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hk : ScaleTight u X)
    (hp : Localized u (fun i => (d i).model) X b) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in u, ∀ q : Cut (A i),
      ε ≤ |(d i).action 0 b - q.action 0 b| → ∃ c ∈ D,
        δ ≤ |below q.model (X i) b c - below (d i).model (X i) b c| := by
  have hx : ∀ᶠ i in u, ‖packet d b X i‖ = 1 := by simpa only [packet_norm] using hn
  obtain ⟨D,δ,hδ,ht⟩ := VolumeDetectLaw.finite_thresholds hx ((localized_iff b).mp hp)
    ((preserved_scale (fun i => (d i).model) b).mpr hk) hε
  refine ⟨D,δ,hδ,?_⟩
  filter_upwards [ht] with i hi q hq
  obtain ⟨c,hc,he⟩ := hi _ hq
  have hh : run ((d i).action 0 b - q.action 0 b) (packet d b X i) =
      (history q.model).U 0 b (X i) := by
    rw [packet,Cut.history_eq,Cut.history_eq,← run_add]
    congr 1
    ring
  rw [hh] at he
  exact ⟨c,hc,he⟩

theorem strong_iff (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hk : ScaleTight u X)
    (hp : Localized u (fun i => (d i).model) X b) :
    Tendsto (fun i => ‖packet e b X i - packet d b X i‖) u (𝓝 0) ↔
      Tendsto (actionDiff d e b) u (𝓝 0) := by
  refine ⟨fun ht => (readings_iff d e hn hk hp).mp ?_,
    states d e (hn.mono fun _ h => h.le) hp⟩
  intro c
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hn,ht.eventually_lt_const (half_pos hε)] with i hi hi'
  rw [Real.dist_eq,sub_zero]
  have hv : ‖packet e b X i‖ ≤ 1 := (packet_norm _ _).le.trans hi.le
  have hu : ‖packet d b X i‖ ≤ 1 := (packet_norm _ _).le.trans hi.le
  exact (VolumeDetectLaw.mass_control hv hu c).trans_lt (by linarith only [hi'])

#print axioms finite_readings
#print axioms strong_iff

end ADM.Gowdy.VolumeChoice
