import SliceRodLimit
import SliceRodBoth

/-! # Relational positions and an obstruction independent of the origin density -/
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
open Reduction Motion LocalAction.Torus
variable {D k : ℝ}

/-- The state is picked independently of both references. Even antipodal
argument planes allow full response at some pair of sites. -/
theorem obstruction (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ r t : ℝ, |r| ≤ D → |t| ≤ D → t ≠ r →
      ∃ v : ↥neutral, ‖v‖ = 1 ∧ ∀ (P Q : Origin),
      ∃ x y : X, chord x y = 1 ∧ C*h * |t-r| <
        ‖⟪v,(reading P β ρ w h r x * reading Q β ρ w h t y -
          reading Q β ρ w h t y * reading P β ρ w h r x) v⟫_ℂ‖ := by
  obtain ⟨k,D,hk,hD,hg⟩ := Reduction.response w hb β ρ
  refine ⟨k/2,D,half_pos hk,hD,?_⟩
  filter_upwards [hg] with h q r t hr ht hn
  obtain ⟨v,hv,hx⟩ := both q hr ht hn
  refine ⟨v,hv,?_⟩
  intro P Q
  obtain ⟨x,y,hx,hy,hc⟩ := hx P Q π 0
  rw [show k/2*h=k*h/2 by ring]
  refine ⟨x,y,le_antisymm (chord_le_one _ _) ?_,hc⟩
  simpa only [hx,hy,sub_zero,Real.sin_pi_div_two,abs_one] using chord_coord_le x y 0
#print axioms obstruction

end Rod

end ADM.Slice
