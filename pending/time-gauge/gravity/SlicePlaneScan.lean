import SlicePlaneSample

/-! # One physical input probes every parallel plane -/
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
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)
open Reduction LocalAction.Torus ContinuousLinearMap
open NeutralPoint (evolvedFull_selfAdjoint evolvedFull_compress evolved evolvedFull_covariant
  siteVelocity siteVelocity_covariant evolvedFull_deriv T_fixed T)
local notation "J" => neutral.subtypeₗᵢ
variable {B : Op Space} {R : ℝ}

/-- The actual full commutator in a physical state. No intermediate
projection to zero total momentum. -/
def signal (r t : ℝ) (x y : X) (v : ↥neutral) : ℂ :=
  ⟪v.val,(evolvedFull β ρ w h r x 0 1 * evolvedFull β ρ w h t y 0 1 -
          evolvedFull β ρ w h t y 0 1 * evolvedFull β ρ w h r x 0 1) v.val⟫_ℂ

theorem move (r t : ℝ) (x y : X) (v : ↥neutral) :
    signal β ρ w h r t (y+x) y v = signal β ρ w h r t x 0 v := by
  unfold signal
  conv => rhs; rw [← (T y).inner_map_map]
  simp only [sub_apply,mul_apply,map_sub,evolvedFull_covariant,T_fixed,add_zero]

theorem maximal (x : X) (hx : x 0 = π) (y : X) :
    chord (y + x) y = 1 := by
  apply le_antisymm (chord_le_one _ _)
  have he : (y+x) 0 - y 0 = π := by simp [hx]
  simpa only [he,Real.sin_pi_div_two,abs_one] using chord_coord_le (y+x) y 0

theorem scan (hb : IsSelfAdjoint B) (hr : 0 ≤ R)
    (hg : R < ‖compress J (evolvedFull β ρ w h t 0 0 1) * compress J B -
          compress J B * compress J (evolvedFull β ρ w h t 0 0 1)‖) :
    ∃ v : ↥neutral, ‖v‖ = 1 ∧ ∀ d : ℝ, ∃ z : X, z 0 = d ∧
      R < ‖⟪v.val,(evolvedFull β ρ w h t z 0 1 * B -
        B * evolvedFull β ρ w h t z 0 1) v.val⟫_ℂ‖ := by
  obtain ⟨v,hv,hk⟩ := unit_test
    (compress_selfAdjoint J (evolvedFull_selfAdjoint _ _ _ _ _ _ _ _))
    (compress_selfAdjoint J hb) hr hg
  rw [evolvedFull_compress] at hk
  exact ⟨v,hv,sample β ρ w h t hb 0 v hk⟩
#print axioms move
#print axioms maximal
#print axioms scan

end Plane

end ADM.Slice
