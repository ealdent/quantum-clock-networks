import SliceRodMeter

/-! # Detecting noncommutation within any chosen plane of relative coordinates -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Rod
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
open NeutralPoint (value value_cont value_bounded pointFull_uniform mean mean_invariant
  evolved pathFull metric_turn point_eq_average)
open TorusSpace (R eval avg avg_one avg_translate translate eval_translate)
open AntiWick.Infinite (physical physical_selfAdjoint)
open AntiWick.Infinite.Packet (orbit orbit_bound orbit_continuous orbit_invariant)
open Plane (Arc Mean)
variable {i : I} {j : I} {c₀ r : ℝ}
local notation "J" => neutral.subtypeₗᵢ
variable (P : Origin) {f : Labels → ℝ} {C : ℝ}
open AntiWick.Infinite.Packet (turn_commute)
open ContinuousLinearMap
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

open LocalAction.Torus

/-- The first entry on any chosen plane can be replaced by an actual
relative-position reading while retaining a strict contrast. -/
theorem select (x₀ : ℝ) (E : End) (v : ↥neutral) {d : ℝ}
    (hr : d < ‖⟪v,(LocalForm.metric β ρ w h t * E -
        E * LocalForm.metric β ρ w h t) v⟫_ℂ‖) :
    ∃ x : X, x 0 = x₀ ∧ d < ‖⟪v,(reading P β ρ w h t x * E -
        E * reading P β ρ w h t x) v⟫_ℂ‖ := by
  let b := x₀ • axis 0
  obtain ⟨y,hy⟩ := ((physical_plane P β ρ w h t b).commutator E v v).pick hr
  obtain ⟨z,hz⟩ := ((loop_mean P β ρ w h t (b + y • axis 1)).commutator E v v).pick hy
  exact ⟨_,by simp [b,axis],hz⟩

theorem swap (A B : End) (v : ↥neutral) :
    ‖⟪v,(A*B-B*A) v⟫_ℂ‖ = ‖⟪v,(B*A-A*B) v⟫_ℂ‖ := by
  rw [← neg_sub (B*A), neg_apply, inner_neg_right,norm_neg]
#print axioms select
#print axioms swap

end Rod

end ADM.Slice
