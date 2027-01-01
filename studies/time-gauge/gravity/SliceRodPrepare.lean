import SliceRodAuto
import SliceRodVacuum
import SliceRodMeter

/-! # Testing the contrast in a normalized physical state -/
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
open TorusSpace (translate_add translate_mul translate_smul translate_sub translate_translate
  translate_zero avg_pos_of_point eval_ext)
open NeutralPoint (Equivariant orbit_eval mean_cont orbit_value)
variable {x : Point} {q : R} {p : Labels → R} {L : ℝ}
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)
open AntiWick.Infinite (vacuum vacuum_unit)
open ContinuousLinearMap
open Quantum.Sharp.Free (path)
open Quantum.TorusUnitary (Path)
set_option maxRecDepth 4200

def fixedRead (x : Point) : End :=
  compress J (spot (auto β ρ w h t) β ρ w h t x)

theorem gap_of_variation {x : Point}
    (hx : ∃ z, value β ρ w h t x 0 1 z ≠ value β ρ w h t 0 0 1 z) :
    (⟪vacuum,fixedRead β ρ w h t x vacuum⟫_ℂ).re <
      (⟪vacuum,fixedRead β ρ w h t 0 vacuum⟫_ℂ).re := by
  unfold fixedRead spot
  rw [Origin.reduce,Origin.reduce]
  refine vacuum_gap ((auto β ρ w h t).score_cont (value_cont β ρ w h t 0 0 1))
    ((auto β ρ w h t).score_cont (value_cont β ρ w h t x 0 1)) _ _ _ _ ?_ ?_
  · intro z
    rw [auto_score,auto_score]
    exact peak (sensitivity_pos β ρ w h t).le _ _
  · obtain ⟨z,hz⟩ := hx
    refine ⟨z,?_⟩
    rw [auto_score,auto_score]
    exact strict (sensitivity_pos β ρ w h t) hz

theorem evolved_read (x : Point) :
    reading (auto β ρ w h t) β ρ w h t x =
      view (path β ρ w h) h (fixedRead β ρ w h t x) t :=
  NeutralPoint.compress_view (path β ρ w h) (pathFull β ρ w h) J (fun _ _ => rfl)
    h (spot _ _ _ _ _ _ x) t

def prepared : ↥neutral := (path β ρ w h).U h⁻¹ t 0 vacuum

theorem prepared_unit : ‖prepared β ρ w h t‖ = 1 := by
  rw [prepared,Path.U_norm,vacuum_unit]

theorem prepared_read (x : Point) :
    ⟪prepared β ρ w h t,reading (auto β ρ w h t) β ρ w h t x
      (prepared β ρ w h t)⟫_ℂ = ⟪vacuum,fixedRead β ρ w h t x vacuum⟫_ℂ := by
  rw [evolved_read,prepared,view,mul_apply,mul_apply,Path.U_inverse]
  exact ((path β ρ w h).evolve h⁻¹ t 0).inner_map_map _ _
#print axioms gap_of_variation
#print axioms evolved_read
#print axioms prepared_unit
#print axioms prepared_read

end Rod

end ADM.Slice
