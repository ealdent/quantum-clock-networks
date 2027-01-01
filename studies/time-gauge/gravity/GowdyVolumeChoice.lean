import GowdyVolumeChoiceLower

/-! # Finite offsets preserve localization and remain visible until they vanish -/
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

open VolumeChart VolumeUnitary

theorem lower_diff {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (b : ℝ) :
    actionDiff d (fun i => lower (d i) (hr i)) b = (fun i => b*r i) := by
  funext i
  simp only [actionDiff,difference,sub_zero]

theorem lower_iff (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hk : ScaleTight u X)
    (hp : Localized u (fun i => (d i).model) X b) (hb : b ≠ 0)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    (∀ c : ℝ, Tendsto (fun i =>
      below (lower (d i) (hr i)).model (X i) b c - below (d i).model (X i) b c)
      u (𝓝 0)) ↔ Tendsto r u (𝓝 0) := by
  rw [readings_iff d (fun i => lower (d i) (hr i)) hn hk hp,lower_diff d hr]
  constructor
  · intro h
    simpa only [inv_mul_cancel_left₀ hb,mul_zero] using h.const_mul b⁻¹
  · intro h
    simpa only [mul_zero] using h.const_mul b

theorem retains_tightness (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1)
    (hp : Localized u (fun i => (d i).model) X b)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {M : ℝ} (hM : ∀ᶠ i in u, r i ≤ M) :
    Localized u (fun i => (lower (d i) (hr i)).model) X b := by
  refine (cut_iff d (fun i => lower (d i) (hr i)) b hn (M := |b| * M) ?_).mpr hp
  filter_upwards [hM] with i hi
  rw [difference,sub_zero,abs_mul,abs_of_nonneg (hr i)]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

#print axioms lower_diff
#print axioms lower_iff
#print axioms retains_tightness

end ADM.Gowdy.VolumeChoice
