import SlicePlaneBand

/-! # Positive separation of the two entire supports in the label torus -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Plane
open Pair Quantum MeasureTheory
open scoped InnerProduct Real
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (turn)
open AntiWick.Infinite (neutral Space End component operator operator_inner operator_norm
  operator_selfAdjoint AllMode analyze law weak_integrable)
open AntiWick.Infinite.Packet (circle circle_continuous circle_bound turn_continuous)
variable {s c a h t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1800000

open LocalAction.Torus
variable {f g : ℝ → ℝ} {b d e : ℝ}

theorem slab_distance (hf : Slab f b d) (hg : Slab g (b+π) e) :
    0 < Real.cos ((d+e)/2) ∧
    ∀ x y : X, f (x 0) ≠ 0 → g (y 0) ≠ 0 →
      Real.cos ((d+e)/2) ≤ chord x y := by
  have hp := hf.pos
  have hq := hg.pos
  have hl : (d+e)/2 < π/2 := by linarith [hf.small,hg.small]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hl⟩,?_⟩
  intro x y hx hy
  obtain ⟨ha,hb⟩ := gap hf hg hx hy
  rw [chord_symm]
  refine (le_trans ?_ (le_abs_self _)).trans (chord_coord_le y x 0)
  rw [show (y 0 - x 0)/2 = ((y 0 - x 0 - π)/2) + π/2 by ring,
    Real.sin_add_pi_div_two,← Real.cos_abs ((y 0 - x 0 - π)/2)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos]) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem Reads.identify {Y : Op Space} (hf : Slab f b d)
    (hr : Reads β ρ w h t f Y) : Y = strip β ρ w h t := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  exact (hr u v).trans (reads_strip β ρ w h t hf u v).symm
#print axioms slab_distance
#print axioms Reads.identify

end Plane

end ADM.Slice
