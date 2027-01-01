import SlicePlaneTransport

/-! # Arbitrary prescribed offsets survive point sampling on a fixed neutral input -/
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
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)
open Reduction LocalAction.Torus ContinuousLinearMap
open NeutralPoint (evolvedFull_selfAdjoint evolvedFull_compress evolved evolvedFull_covariant
  siteVelocity siteVelocity_covariant evolvedFull_deriv T_fixed T)
local notation "J" => neutral.subtypeₗᵢ
variable {B : Op Space} {R : ℝ}

theorem strip_self : IsSelfAdjoint (strip β ρ w h t) :=
  view_selfAdjoint _ _ (operator_selfAdjoint _ _ _) _

theorem strip_comm (hb : IsSelfAdjoint B) (x : X) (v : ↥neutral) :
    ⟪v,(evolved β ρ w h t x 0 1 * compress J B -
      compress J B * evolved β ρ w h t x 0 1) v⟫_ℂ =
    ⟪v.val,(strip β ρ w h t * B - B * strip β ρ w h t) v.val⟫_ℂ := by
  rw [← evolvedFull_compress,
    reduced_form J (evolvedFull_selfAdjoint _ _ _ _ _ _ _ _) hb,
    evolvedFull_compress,comm_form (strip_self β ρ w h t) hb,strip_restrict β ρ w h t x]
  rfl

/-- One plane can be fixed before selecting the point, at any offset. -/
theorem sample (hb : IsSelfAdjoint B) (x : X) (v : ↥neutral)
    (hr : R < ‖⟪v,(evolved β ρ w h t x 0 1 * compress J B -
      compress J B * evolved β ρ w h t x 0 1) v⟫_ℂ‖) (a₀ : ℝ) :
    ∃ z : X, z 0 = a₀ ∧ R <
      ‖⟪v.val,(evolvedFull β ρ w h t z 0 1 * B -
        B * evolvedFull β ρ w h t z 0 1) v.val⟫_ℂ‖ := by
  rw [strip_comm β ρ w h t hb x v] at hr
  let b := a₀ • axis 0
  obtain ⟨y,hy⟩ := ((strip_mean β ρ w h t b).commutator B v.val v.val).pick hr
  obtain ⟨z,hz⟩ := ((wire_mean β ρ w h t (b + y • axis 1)).commutator B v.val v.val).pick hy
  exact ⟨_,by simp [b,axis],hz⟩
#print axioms strip_self
#print axioms strip_comm
#print axioms sample

end Plane

end ADM.Slice
