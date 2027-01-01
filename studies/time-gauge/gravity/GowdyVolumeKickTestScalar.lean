import GowdyVolumeKickTestGap
import GowdyVolumeBranchTest

/-! # One input and one common threshold

The sharp event at log area t accepts log volumes strictly above c.
Both displacements contain the same 3t/4 drift. The scalar input
depends on the fixed field grid, time and threshold, independently
of the number of spatial sites. -/

noncomputable section
namespace ADM.Gowdy.VolumeKickTest
open Filter Set MeasureTheory
open VolumeAdditive (action limit)
open VolumeSize (original shifted)
open VolumeRotor (lattice regulator)
open VolumeTrial (state state_norm)
open VolumeSequence
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
open ArealWindow (law)
open VolumeProp (Model)
open VolumeCrossing (crossing)

structure Perfect (m : ℕ) [NeZero m] (δ η hbar t c : ℝ) (g : Weyl.H) : Prop where
  unit : ‖g‖ = 1
  original : law g (window (action (VolumeSize.original m δ η hbar)) (above t c)) = 1
  moving : law g (window (action (shifted m δ η hbar)) (above t c)) = 0

variable {m : ℕ} [NeZero m] {δ η hbar t c : ℝ} {g : Weyl.H}

theorem of_gap (ht : action (shifted m δ η hbar) t < action (original m δ η hbar) t) (c : ℝ) :
    ∃ g : Weyl.H, Perfect m δ η hbar t c g := by
  obtain ⟨g, hg, hs, ho⟩ := VolumeBranch.scalar_at ht c
  exact ⟨g, hg, ho, hs⟩

theorem discriminate (hm : 3 ≤ m) (hδ : 2 ≤ δ) (hη : 2 ≤ η) (hℏ : 0 < hbar) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ≠ 0 → |t| < r → ∀ c : ℝ,
      ∃ g : Weyl.H, Perfect m δ η hbar t c g := by
  obtain ⟨r, hr, ht⟩ := radius hm hδ hη hℏ
  exact ⟨r, hr, fun t hn hl => of_gap (ht t hn hl)⟩

namespace Perfect

variable (h : Perfect m δ η hbar t c g)

include h in
theorem input_unit (N : ℕ) [NeZero N] :
    ‖encode (N:ℝ) (state N m δ η hbar) g‖ = 1 := by
  rw [encode_norm, h.unit, state_norm, one_mul]

variable {N : ℕ → ℕ} [∀ i, NeZero (N i)] (hN : Tendsto N atTop atTop)

local notation "x" => fun n => encode (N n:ℝ) (state (N n) m δ η hbar) g
local notation "A" => fun n => regulator (N n) m δ η hbar
local notation "B" => fun n => VolumeMoving.physical (lattice (N n) m δ η hbar)

include h hN

theorem original_limit :
    Tendsto (fun n => ‖project (A n) (above t c) (x n)‖^2) atTop (𝓝 1) := by
  have ht := original_matches m δ η hbar hN (above t c) g
  rw [h.original, ENNReal.toReal_one] at ht
  exact ht

theorem moving_limit :
    Tendsto (fun n => ‖project (B n) (above t c) (x n)‖^2) atTop (𝓝 0) := by
  have ht := moving_matches m δ η hbar hN (above t c) g
  rw [h.moving, ENNReal.toReal_zero] at ht
  exact ht

theorem probability_gap :
    Tendsto (fun n => ‖project (A n) (above t c) (x n)‖^2 -
      ‖project (B n) (above t c) (x n)‖^2) atTop (𝓝 1) := by
  simpa only [sub_zero] using (h.original_limit hN).sub (h.moving_limit hN)

theorem crossing_limits :
    Tendsto (fun n => ‖(crossing (A n) c).event (measurableSet_Iic (a := t)) (x n)‖^2)
      atTop (𝓝 1) ∧
    Tendsto (fun n => ‖(crossing (B n) c).event (measurableSet_Iic (a := t)) (x n)‖^2)
      atTop (𝓝 0) := by
  simpa only [project_above] using And.intro (h.original_limit hN) (h.moving_limit hN)

end Perfect

#print axioms Perfect
#print axioms Perfect.unit
#print axioms Perfect.original
#print axioms Perfect.moving
#print axioms of_gap
#print axioms discriminate
#print axioms Perfect.input_unit
#print axioms Perfect.original_limit
#print axioms Perfect.moving_limit
#print axioms Perfect.probability_gap
#print axioms Perfect.crossing_limits

end ADM.Gowdy.VolumeKickTest
