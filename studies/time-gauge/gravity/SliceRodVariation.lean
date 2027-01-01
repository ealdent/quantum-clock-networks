import SliceRodVariationMode
import TorusAtlasVacuum

/-! # A nonconstant raw metric component at every positive detector scale -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum
open scoped Real
open TorusSpace (R Point eval axis eval_ext cs)
open TorusAtlas (Atlas Coord frame modeUnit)
open TorusAtlas.Clip (Window Labels encode data_mem time time_mem recover)
open TensorForm (Ray shift)
open LatticeTT (TT pol tensor)
open LocalHessian (sine sine_eval phase)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1500000
variable {s c a h : ℝ} {u : Atlas s c}

open Sharp.Free.Clock (point)
open Osgood (unitFrame)

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

namespace Rod

/-- One label works for every time in the clipped chart. -/
def label (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a h : ℝ) : Labels :=
  (Real.sqrt h)⁻¹ • encode (unitFrame β) ρ (amp a • mode) 0

def datum (s a t : ℝ) : TorusAtlas.State := (time s a (s+t),amp a • mode,0)

theorem decode (hh : 0 < h) (t : ℝ) :
    point β ρ w t (Real.sqrt h • label β ρ a h) = datum s a t := by
  rw [label,smul_inv_smul₀ (Real.sqrt_pos.mpr hh).ne']
  exact recover (unitFrame β) ρ w (small w.pos)
    (by rw [norm_zero]; exact div_nonneg w.pos.le (by norm_num)) _

theorem inside (w : Window u a) (t : ℝ) : TorusAtlas.Ball s u.t (datum s a t) := by
  apply w.inside
  have h := w.pos
  simp only [TorusAtlas.Clip.domain,datum,Metric.mem_closedBall,Prod.dist_eq,
    Real.dist_eq,dist_zero_right,norm_zero,max_le_iff]
  exact ⟨time_mem h s (s+t),(small h).trans (by linarith),h.le⟩

/-- Vacuum constraint data at each fixed scale. No evolution of the label is used. -/
theorem vacuum (w : Window u a) (t : ℝ) :
    LatticeExact.Vacuum c (u.z (datum s a t)) (u.W (datum s a t)) := by
  have hd := inside w t
  apply (u.vacuum_iff hd).mpr
  have hk : u.K (datum s a t) = 0 := by
    rw [u.K_eq hd]
    exact map_zero frame
  funext j
  simp [TorusAtlas.Atlas.charge,hk,LatticeLift.flux]

theorem profile (hh : 0 < h) (t : ℝ) (x : Point) :
    value β ρ w h t x 0 1 (label β ρ a h) =
      Real.exp (2*time s a (s+t)) * (amp a * Real.cos (x 2)) := by
  rw [value,SymbolMetric.metric,decode β ρ w hh t,u.decoded_metric (inside w t)]
  simp [datum,map_smul,Pi.smul_apply,delta,mode_entry]

end Rod

/-- The same pair of marked sites and the same label work for all times.
The difference has a definite sign and an explicit positive amplitude. -/
theorem spatial_contrast (hh : 0 < h) (t : ℝ) :
    value β ρ w h t 0 0 1 (Rod.label β ρ a h) -
      value β ρ w h t (π • axis 2) 0 1 (Rod.label β ρ a h) =
      2 * Real.exp (2*time s a (s+t)) * Rod.amp a := by
  rw [Rod.profile β ρ w hh,Rod.profile β ρ w hh]
  simp [axis]
  ring

theorem spatial_variation_fixed (hh : 0 < h) :
    ∃ z : Labels, ∀ t : ℝ,
      value β ρ w h t (π • axis 2) 0 1 z < value β ρ w h t 0 0 1 z := by
  refine ⟨Rod.label β ρ a h,fun t => sub_pos.mp ?_⟩
  rw [spatial_contrast β ρ w hh t]
  have hp := Rod.amp_pos w.pos
  positivity

theorem spatial_variation (hh : 0 < h) (t : ℝ) :
    ∃ (z : Labels) (x : Point), value β ρ w h t x 0 1 z ≠ value β ρ w h t 0 0 1 z := by
  obtain ⟨z,hz⟩ := spatial_variation_fixed β ρ w hh
  exact ⟨z,π • axis 2,(hz t).ne⟩

#print axioms Rod.decode
#print axioms Rod.vacuum
#print axioms Rod.profile
#print axioms spatial_contrast
#print axioms spatial_variation_fixed
#print axioms spatial_variation
end ADM.Slice.NeutralPoint
