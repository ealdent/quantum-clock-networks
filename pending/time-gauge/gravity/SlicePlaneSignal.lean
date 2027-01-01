import SlicePlaneScan

/-! # Physical detection at prescribed normal offsets and a fixed pair of sites -/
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

/-- Any pair of distinct times in the response interval. A single unit
vector can be picked before choosing the desired separation on axis 0.
The remaining two coordinates can depend on that separation. -/
theorem finite_time (g : Response (fun t x => evolved β ρ w h t x 0 1) C D)
    (hr : |r| ≤ D) (ht : |t| ≤ D) (hne : t ≠ r) :
    ∃ v : ↥neutral, ‖v‖ = 1 ∧ ∀ d : ℝ, ∃ z : X, z 0 = d ∧
      ∀ y : X, C/2 * |t-r| < ‖signal β ρ w h r t (y + z) y v‖ := by
  have hlt : C/2 * |t-r| < C * |t-r| :=
    mul_lt_mul_of_pos_right (half_lt_self g.pos) (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hu := g.lower r t hr ht 0 0
  simp only at hu
  rw [← evolvedFull_compress,← evolvedFull_compress] at hu
  have hc := g.pos
  obtain ⟨v,hv,hz⟩ := scan β ρ w h
    (evolvedFull_selfAdjoint β ρ w h t 0 0 1) (by positivity) (hlt.trans_le hu)
  refine ⟨v,hv,fun d => ?_⟩
  obtain ⟨z,hz,hm⟩ := hz d
  refine ⟨z,hz,fun y => ?_⟩
  rw [move]
  exact hm

/-- A stronger quantifier order over nearby times, with the pair fixed
before the time difference. The velocity test also holds at those sites. -/
theorem fixed_pair (g : Response (fun t x => evolved β ρ w h t x 0 1) C D)
    (hr : |r| < D) (ha : |r| < a) :
    ∃ v : ↥neutral, ‖v‖ = 1 ∧ ∀ d : ℝ, ∃ z : X, z 0 = d ∧
      C/2 < ‖⟪v.val,(evolvedFull β ρ w h r z 0 1 * siteVelocity β ρ w h r 0 0 1 -
        siteVelocity β ρ w h r 0 0 1 * evolvedFull β ρ w h r z 0 1) v.val⟫_ℂ‖ ∧
      ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y : X,
        C/2 * |t-r| < ‖signal β ρ w h r t (y + z) y v‖ := by
  have hp := g.pos
  obtain ⟨v,hv,hz⟩ := scan β ρ w h
    (siteVelocity_selfAdjoint β ρ w h ha 0 0 1) (by positivity)
    ((half_lt_self hp).trans_le (vacuum_velocity g hr ha 0))
  refine ⟨v,hv,fun d => ?_⟩
  obtain ⟨z,hz,hm⟩ := hz d
  refine ⟨z,hz,hm,?_⟩
  filter_upwards [test_persists _ (evolvedFull_deriv β ρ w h ha 0 0 1) hm] with t ht y
  rw [move]
  exact ht
#print axioms finite_time
#print axioms fixed_pair

end Plane

end ADM.Slice
