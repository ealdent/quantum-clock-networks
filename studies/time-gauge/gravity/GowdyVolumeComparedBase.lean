import GowdyVolumeFloor
import GowdyVolumeKernel
import GowdyVolumeDrift

/-! # Comparison of rotor readings with and without maximal subtraction

The momentum carrier of the launch packet is the number of sites.
The subtracted dynamics applies the scalar multiplier at negative action,
so the comparison tests the original law at a larger threshold for
positive integrated subtraction. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompared
open VolumeSharp VolumePack VolumeFlow VolumeEscape History
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

/-- Actual reading for the optimal scalar subtraction on the physical space. -/
def subtracted (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) : Plane → ℝ :=
  law (rotorCut N m δ η hbar).model (input N m δ η hbar)

/-- Displacement of the volume threshold by an action depending on log area. -/
def translated (F : Plane → ℝ) (f : ℝ → ℝ) (p : Plane) : ℝ :=
  F (p.1,p.2 + f p.1)

section Rotor

variable (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)

theorem prob (p : Plane) : subtracted N m δ η hbar p ∈ Icc 0 1 := by
  refine ⟨below_nonneg _ _ _ _,(below_le (rotorCut N m δ η hbar).model
    (input N m δ η hbar) p.1 p.2).trans_eq ?_⟩
  rw [normalized,one_pow]

theorem cone {a b c d : ℝ} (hab : a ≤ b) (hd : d ≤ c + 3/4*(b-a)) :
    subtracted N m δ η hbar (b,d) ≤ subtracted N m δ η hbar (a,c) :=
  slice_cone (rotorCut N m δ η hbar).model hab hd _

theorem approx (b c d : ℝ) :
    |subtracted N m δ η hbar (b,c) - reading N m δ η hbar (b,c+d)| ≤
      2 * |VolumeFloor.scaled N m δ η hbar b| / N +
      |VolumeFloor.scaled N m δ η hbar b - d| / (2*Real.pi) := by
  let A := physical (lattice N m δ η hbar)
  let D := rotorCut N m δ η hbar
  have hs : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hx := (carrier N m δ η hbar).evolve A 0 b
  have hn : ‖(history A).U 0 b (input N m δ η hbar)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map,normalized]
  have he := VolumeDrift.mass_approx hs hx hn (-(D.action 0 b)) (-d) c
  rw [sub_neg_eq_add,neg_div,abs_neg,neg_sub_neg,abs_sub_comm d] at he
  change |below D.model _ b c - below A _ b (c+d)| ≤ _
  rw [below,below,slice_apply,slice_apply,D.history_eq]
  exact he

end Rotor

#print axioms subtracted
#print axioms translated
#print axioms prob
#print axioms cone
#print axioms approx

end ADM.Gowdy.VolumeCompared
