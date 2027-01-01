import SliceSpatialAction

/-! Exact scale dependence before restriction to the neutral subspace. -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (Point axis eval)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels time time_eq time_mem data_mem)
open Sharp.Free.Clock (point)
open AntiWick (character turn)
open AntiWick.Infinite (AllMode AllOcc neutral component momentum Space End operator operator_inner operator_norm operator_selfAdjoint analyze analyze_sum mode law law_integral_turn)
open TorusUnitary (Path)
open Osgood (Detector TimeContinuous clockK clock_regular atPlanck)
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
variable {s c a : ℝ} {u : Atlas s c}

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h r t : ℝ)

/-- The freely specified chart configuration is unchanged when only the
time slot moves. This identity is on the strong chart, at every label. -/
theorem metric_scale (z : Labels) :
    SymbolMetric.metric β ρ w h r z =
      Real.exp (2 * (time s a (s+r) - time s a (s+t))) • SymbolMetric.metric β ρ w h t z := by
  have inside (v : ℝ) :
      TorusAtlas.Ball s u.t (point β ρ w v (Real.sqrt h • z)) :=
    w.inside _ (data_mem β ρ w.pos (time_mem w.pos s (s+v)) _ _)
  have he : Real.exp (2 * (time s a (s+r) - time s a (s+t))) *
      Real.exp (2 * (point β ρ w t (Real.sqrt h • z)).1) =
      Real.exp (2 * (point β ρ w r (Real.sqrt h • z)).1) := by
    rw [← Real.exp_add]
    congr 1
    change 2 * (time s a (s+r) - time s a (s+t)) + 2 * time s a (s+t) = 2 * time s a (s+r)
    ring
  rw [SymbolMetric.metric,SymbolMetric.metric,u.physical_metric,u.physical_metric,
    u.X_eq (inside r),u.X_eq (inside t),smul_smul,he]
  rfl

theorem value_scale (x : X) (i k : I) (z : Labels) :
    value β ρ w h r x i k z = Real.exp (2 * (time s a (s+r) - time s a (s+t))) *
      value β ρ w h t x i k z := by
  unfold value
  rw [metric_scale β ρ w h r t,Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul]

theorem pointFull_scale (x : X) (i k : I) :
    pointFull β ρ w h r x i k =
      Real.exp (2 * (time s a (s+r) - time s a (s+t))) • pointFull β ρ w h t x i k := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right]
  unfold pointFull
  rw [operator_inner,operator_inner,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [value_scale β ρ w h r t,Complex.ofReal_mul]
  ring

/-- One fixed operator suffices on the closed clock window. -/
theorem pointFull_interior {r t : ℝ} (hr : |r| ≤ a) (ht : |t| ≤ a) (x : X) (i k : I) :
    pointFull β ρ w h r x i k = Real.exp (2 * (r-t)) • pointFull β ρ w h t x i k := by
  rw [pointFull_scale β ρ w h r t,time_eq (by simpa using hr : |s+r-s| ≤ a),
    time_eq (by simpa using ht : |s+t-s| ≤ a),add_sub_add_left_eq_sub]

#print axioms metric_scale
#print axioms pointFull_scale
#print axioms pointFull_interior
end ADM.Slice.NeutralPoint
