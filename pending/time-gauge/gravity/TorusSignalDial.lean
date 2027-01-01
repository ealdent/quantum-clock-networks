import TorusSignalWeighted
import TorusClipFlow
import TorusPressurePanel

/-! # Vary the common square root of Planck's constant at fixed widths -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window symbol energy)
variable {s c a : ℝ} {u : Atlas s c} (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ha : Window u a) (j : Site)

/-- Only positive m enter the limits. A positive fallback makes the frame total. -/
def dial (m : ℝ) : ScaleTT.Frame :=
  { b with unit := if 0 < m then m else 1
           positive := by split <;> first | assumption | norm_num }

theorem dial_unit {m : ℝ} (hm : 0 < m) : (dial b m).unit = m := if_pos hm

theorem dial_hbar {m : ℝ} (hm : 0 < m) : (dial b m).hbar = m^2 := by
  rw [ScaleTT.Frame.hbar,dial_unit b hm]

include ha in
theorem center_inside : |s-s| ≤ a := by simpa using ha.pos.le

theorem read_dial (g : Fin 5) {m : ℝ} (hm : 0 < m) :
    read g j (energy (dial b m) ρ ha s) = witness g j (symbol b ρ ha m s) := by
  rw [TorusAtlas.Clip.energy_eq _ _ _ (center_inside ha),TorusAtlas.Clip.op,
    read_physical,dial_unit b hm]
  rfl

theorem read_limit (g : Fin 5) :
    Tendsto (fun m => read g j (energy (dial b m) ρ ha s) / m^3) (𝓝[>] 0)
      (𝓝 (coefficient b ρ j u g)) := by
  refine (TorusAtlas.Clip.Pressure.panel b ρ ha g j).response.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  exact congrArg (· / m^3) (read_dial b ρ ha j g hm).symm

theorem mixed_limit :
    Tendsto (fun m => signal j (energy (dial b m) ρ ha s) / m^3) (𝓝[>] 0)
      (𝓝 (amplitude b ρ s j)) :=
  signal_limit b ρ j u (read_limit b ρ ha j)

#print axioms read_dial
#print axioms mixed_limit
end ADM.Quantum.AntiWick.Infinite.Signal
