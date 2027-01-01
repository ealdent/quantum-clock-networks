import SliceSymbolMetricBase

/-! # The exact neutral-sector anti-Wick operator of the spatial reading -/
noncomputable section
namespace ADM.Slice.SymbolMetric
open Quantum
open TorusSpace (R Point eval axis)
open TorusAtlas (Atlas State Ball)
open TorusAtlas.Clip (Window Labels data data_mem time time_mem bound_hom rawQ single radial)
open TorusAtlas.Homogeneous (reading reading_exact reading_shift reading_scale)
open Motion.Readout (detector meter)
open Osgood (Detector shearX atPlanck clockK)
open AntiWick (Invariant)
open AntiWick.Infinite (component physical)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000

variable {s c a r h : ℝ} {u : Atlas s c}

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
  (j : Fin 5) (h t : ℝ)

/-- The actual chart expression, evaluated before quantization. -/
def symbol (z : Labels) := a⁻¹ * reading j (metric β ρ w h t z)

theorem symbol_eq :
    symbol β ρ w j h t = ((detector a ρ j).dilate (Real.sqrt h)).value :=
  funext fun z => (reading_eq β ρ w j h t z).symm

theorem symbol_continuous : Continuous (symbol β ρ w j h t) := by
  rw [symbol_eq]
  exact (Motion.Readout.continuous a ρ j).comp (continuous_const.smul continuous_id)

theorem symbol_bound (z : Labels) : |symbol β ρ w j h t z| ≤ 1 := by
  rw [symbol_eq]
  exact ((detector a ρ j).dilate (Real.sqrt h)).bounded z

theorem symbol_invariant (i : Fin 3) : Invariant (AntiWick.Infinite.component i) (symbol β ρ w j h t) := by
  rw [symbol_eq]
  exact ((detector a ρ j).dilate (Real.sqrt h)).invariant i

/-- Exact at each label, without averaging over translations. -/
theorem reading_turn (i : Fin 3) (v : ℝ) (z : Labels) :
    reading j (metric β ρ w h t (AntiWick.turn (AntiWick.Infinite.component i) v z)) =
      reading j (metric β ρ w h t z) :=
  mul_left_cancel₀ (inv_ne_zero w.pos.ne') (symbol_invariant β ρ w j h t i v z)

theorem meter_eq :
    meter a ρ j h =
      physical (symbol β ρ w j h t) (symbol_continuous β ρ w j h t).measurable
        (symbol_bound β ρ w j h t) (symbol_invariant β ρ w j h t) := by
  let B := (detector a ρ j).dilate (Real.sqrt h)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact AntiWick.Infinite.physical_distance B.value B.measurable B.bounded B.invariant
    _ (symbol_continuous β ρ w j h t).measurable (symbol_bound β ρ w j h t)
    (symbol_invariant β ρ w j h t) fun z => by rw [symbol_eq,show B =
      (detector a ρ j).dilate (Real.sqrt h) from rfl,sub_self,abs_zero]

#print axioms symbol_continuous
#print axioms symbol_bound
#print axioms symbol_invariant
#print axioms reading_turn
#print axioms meter_eq
end ADM.Slice.SymbolMetric
