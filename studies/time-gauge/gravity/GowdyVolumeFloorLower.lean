import GowdyVolumeFloorControl

/-! # A strictly positive lower rate in every refined family

The lower bound depends on the left endpoint of the time range. It
holds for all sufficiently large indices and for all later times. -/

noncomputable section
namespace ADM.Gowdy.VolumeFloor
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]

theorem eventually_lower (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    (η : ℕ → ℝ) (a : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in atTop, ∀ b : ℝ, a ≤ b →
      d ≤ rate (N i) (m i) (δ i) (η i) hbar b := by
  have ht : Refines atTop N m δ (fun _ => hbar) (fun _ => a) :=
    ⟨hr.sites,hr.mesh,hr.span,hr.quantum,a,Eventually.of_forall fun _ => le_rfl⟩
  obtain ⟨d,hd,he⟩ := ht.lower η
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with i hi b hb
  refine le_trans ?_ (rate_mono (N i) (m i) (δ i) (η i) hbar hb)
  letI := physical_nontrivial (N := N i) (m := m i) (δ i) (η i) hbar
  have hn : 0 < (N i : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [rate_eq,le_div_iff₀ (sq_pos_of_pos hn),mul_comm,le_ground]
  exact hi

theorem limit_pos (hr : Refines atTop N m δ (fun _ => hbar) (fun _ => 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : ℝ → ℝ}
    (ht : ∀ t, Tendsto
      (fun i => rate (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar t) atTop (𝓝 (g t)))
    (a : ℝ) : 0 < g a := by
  obtain ⟨d,hd,he⟩ := eventually_lower hr η a
  refine hd.trans_le (ge_of_tendsto (ht a) ?_)
  filter_upwards [hφ.tendsto_atTop.eventually he] with i hi
  exact hi a le_rfl

#print axioms eventually_lower
#print axioms limit_pos

end ADM.Gowdy.VolumeFloor
