import GowdyVolumeRobustBand
import GowdyVolumeContrast

/-! # One of two fixed radiation profiles suffices -/
noncomputable section
namespace ADM.Gowdy.VolumeRobust
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1550000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumePhase VolumeStrong VolumeChannel
open VolumeRotor VolumeTrial
open VolumeCrossing (crossing)
open VolumeSubtract (Cut)
open scoped InnerProductSpace ENNReal
variable {N : ℕ → ℕ} [∀ n, NeZero (N n)]
  {m : ℕ} [NeZero m] {δ η hbar c t : ℝ}

local notation "D₀" => fun n => VolumeGraph.fixed (lattice (N n) m δ η hbar)
local notation "S₀" => fun n => (N n:ℝ)
local notation "A₀" => fun n => regulator (N n) m δ η hbar
local notation "B₀" => fun n => VolumeMoving.physical (lattice (N n) m δ η hbar)
local notation "pinned" => fun n => state (N n) m 2 2 hbar
local notation "flat" => fun n => state (N n) m 0 0 hbar
local notation "Ag" => fun i => inferInstanceAs (NormedAddCommGroup (D₀ i))
local notation "Ip" => fun i => inferInstanceAs (InnerProductSpace ℂ (D₀ i))
local notation "Cp" => fun i => inferInstanceAs (CompleteSpace (D₀ i))

theorem band_pair (hN : Tendsto N atTop atTop)
    (D : ∀ n, Cut (A₀ n)) (F : ∀ n, Cut (B₀ n))
    {C ε : ℝ} (hε : 0 < ε)
    (hb : ∀ (n : ℕ) (v : D₀ n), ‖v‖ = 1 → |action (A₀ n) v (N n) t| ≤ C ∧
        |action (B₀ n) v (N n) t| ≤ C)
    (hg : ∀ n, action (A₀ n) (flat n) (N n) t - action (B₀ n) (flat n) (N n) t + ε ≤
      action (A₀ n) (pinned n) (N n) t - action (B₀ n) (pinned n) (N n) t)
    (c : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ n : ℕ, Witness (D n) (F n) (pinned n) (N n) n c t (1-e) ∨
      Witness (F n) (D n) (flat n) (N n) n c t (1-e) := by
  by_contra! h
  have ho (q : ℝ) := VolumeProfile.original_concentrates (N := N) (m := fun _ => m)
    (δ := fun _ => δ) (η := fun _ => η) (hbar := hbar)
    (fun _ => q) (fun _ => q) (Budget.fixed hN _)
  have hm (q : ℝ) := VolumeProfile.moving_concentrates (N := N) (m := fun _ => m)
    (δ := fun _ => δ) (η := fun _ => η) (hbar := hbar)
    (fun _ => q) (fun _ => q) (Budget.fixed hN _)
  have hv (n : ℕ) := state_norm (N n) m 2 2 hbar
  have hw (n : ℕ) := state_norm (N n) m 0 0 hbar
  exact @incompatible D₀ Ag Ip Cp A₀ B₀ pinned flat S₀ c t D F (1-e/2) ε C hv hw
    (tendsto_natCast_atTop_atTop.comp hN) (ho 2) (hm 2) (ho 0) (hm 0)
    (fun n => hb n _ (hv n)) (fun n => hb n _ (hw n)) hε hg (by linarith)
    (@upper_of_no_test D₀ Ag Ip Cp A₀ B₀ pinned S₀ c t D F e hv he (fun i => (h i).1))
    (@upper_of_no_test D₀ Ag Ip Cp B₀ A₀ flat S₀ c t F D e hw he (fun i => (h i).2))

#print axioms band_pair

end ADM.Gowdy.VolumeRobust
