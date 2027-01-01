import TorusMotionFlowReadout
import TorusSharpGenerator

/-! # The physical meter reads the normalized metric of the entire clipped chart -/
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

theorem single_ratio (a x : ℝ) : single 1 (a⁻¹ * x) = a⁻¹ * single a x := by
  simp only [single,radial,mul_pow,inv_pow,one_pow,div_eq_mul_inv,inv_one,mul_one]
  rw [mul_comm (a^2)⁻¹]
  ring

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

theorem raw_reading (hr : |r-s| ≤ a) (j : Fin 5) (m : ℝ) (z : Labels) :
    ((detector a ρ j).dilate m).value z =
      a⁻¹ * reading j (u.q (data β ρ w.pos m r z)) := by
  rw [reading_exact (w.inside _ (data_mem β ρ w.pos hr m z))]
  change single 1 ((a⁻¹ • shearX ρ) ((m • z) (.inl j))) =
    a⁻¹ * (TorusAtlas.Clip.bound w.pos (rawQ β ρ m z)).1 j
  rw [bound_hom,ContinuousLinearMap.smul_apply,smul_eq_mul,single_ratio]
  simp only [rawQ,shearX,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.reCLM_apply,
    Pi.smul_apply,Complex.smul_re]
  ring_nf

/-- This is the same point used in `Sharp.Free.K_value`, including clipping
    the scale to its actual time window. -/
def metric (h t : ℝ) (z : Labels) : Tensor R :=
  u.q (Sharp.Free.Clock.point β ρ w t (Real.sqrt h • z))

theorem reading_eq (j : Fin 5) (h t : ℝ) (z : Labels) :
    ((detector a ρ j).dilate (Real.sqrt h)).value z =
      a⁻¹ * reading j (metric β ρ w h t z) := by
  rw [metric,Sharp.Free.Clock.point,data,AntiWick.Infinite.Packet.Chart.rawQ_scale,
    AntiWick.Infinite.Packet.Chart.rawP_scale]
  exact raw_reading β ρ w (time_mem w.pos s (s+t)) j _ z

theorem same_point (hh : 0 < h) (j : Fin 5) (t : ℝ) (z : Labels) :
    let d := Sharp.Free.Clock.point β ρ w t (Real.sqrt h • z)
    Ball s u.t d ∧ (clockK (atPlanck β h) ρ w t).value z = (-4/c) * u.H d ∧
    ((detector a ρ j).dilate (Real.sqrt h)).value z = a⁻¹ * reading j (u.q d) :=
  ⟨w.inside _ (data_mem β ρ w.pos (time_mem w.pos s (s+t)) _ _),
    Sharp.Free.K_value β ρ w hh t z,reading_eq β ρ w j h t z⟩

theorem shift_scale (j : Fin 5) (h t : ℝ) (z : Labels) (v : Point)
    {b : ℝ} (hb : b ≠ 0) :
    ((detector a ρ j).dilate (Real.sqrt h)).value z =
      a⁻¹ * reading j (b • LatticeChart.shifted v (metric β ρ w h t z)) := by
  rw [reading_scale _ _ hb,reading_shift,reading_eq β ρ w j h t z]

#print axioms single_ratio
#print axioms raw_reading
#print axioms reading_eq
#print axioms same_point
#print axioms shift_scale
end ADM.Slice.SymbolMetric
