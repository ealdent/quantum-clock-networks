import SlicePlaneAntipodal
import SlicePlaneSlab

/-! # A finite resolution nonlocal response on the physical vacuum space -/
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
open NeutralPoint (value value_bounded value_cont mean mean_cont mean_bounded metric_turn
  pointFull pathFull evolvedFull)
open AntiWick.Infinite.Packet (turn_commute)
open TorusSpace (eval eval_translate)

open Reduction LocalAction.Torus ContinuousLinearMap
open NeutralPoint (evolvedFull_selfAdjoint evolvedFull_compress evolved evolvedFull_covariant
  siteVelocity siteVelocity_covariant evolvedFull_deriv T_fixed T)
local notation "J" => neutral.subtypeₗᵢ
variable {B : Op Space} {R : ℝ}
open Motion (WaveBounds)
variable {C D r : ℝ}

/-- Disjoint slabs at a uniform positive distance, with a lower bound
on physical inputs at every pair of unequal times. -/
theorem separated (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {b d e : ℝ} {f g : ℝ → ℝ}, Slab f b d → Slab g (b+π) e →
    0 < Real.cos ((d+e)/2) ∧
    (∀ x y : X, f (x 0) ≠ 0 → g (y 0) ≠ 0 → Real.cos ((d+e)/2) ≤ chord x y) ∧
    ∀ r t : ℝ, |r| ≤ D → |t| ≤ D → t ≠ r →
      ∃ Y Z : Op Space, Reads β ρ w h r f Y ∧ Reads β ρ w h t g Z ∧
      ∃ v : ↥neutral, ‖v‖ = 1 ∧ C*h * |t-r| < ‖⟪J v,(Y*Z-Z*Y) (J v)⟫_ℂ‖ := by
  obtain ⟨k,D,hk,hD,hg⟩ := response w hb β ρ
  refine ⟨k/2,D,half_pos hk,hD,?_⟩
  filter_upwards [hg] with h H b d e f g hf hq
  obtain ⟨hp,hs⟩ := slab_distance hf hq
  refine ⟨hp,hs,?_⟩
  intro r t hr ht hn
  have hy := reads_strip β ρ w h r hf
  have hz := reads_strip β ρ w h t hq
  rw [show k/2*h=k*h/2 by ring]
  exact ⟨_,_,hy,hz,hy.lower hf hq hz H hr ht hn⟩
#print axioms separated

end Plane

end ADM.Slice
