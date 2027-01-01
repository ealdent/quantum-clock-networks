import SlicePlaneSignal

/-! # Physical detection at maximal prescribed separation as Planck scale varies -/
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

/-- Maximal half-chord, uniform in h and the starting epoch. The input,
relative displacement and temporal neighborhood may depend on both. -/
theorem antipodal (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ r : ℝ, |r| < D →
      ∃ (v : ↥neutral) (z : X), ‖v‖ = 1 ∧ z 0 = π ∧
        (∀ y, chord (y+z) y = 1) ∧
        ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, C*h * |t-r| < ‖signal β ρ w h r t (y+z) y v‖ := by
  obtain ⟨k,D,hk,hD,hg⟩ := response w hb β ρ
  refine ⟨k/2,min D a,half_pos hk,lt_min hD w.pos,?_⟩
  filter_upwards [hg] with h g r hr
  obtain ⟨hd,ha⟩ := lt_min_iff.mp hr
  obtain ⟨v,hv,hz⟩ := fixed_pair g hd ha
  obtain ⟨z,he,_,ht⟩ := hz π
  exact ⟨v,z,hv,he,maximal z he,by rwa [show k/2*h=k*h/2 by ring]⟩
#print axioms antipodal

end Plane

end ADM.Slice
