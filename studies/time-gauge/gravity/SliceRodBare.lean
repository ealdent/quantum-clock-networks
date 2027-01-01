import SliceRodScale

/-! # Calibrating the same origin rule at all Planck scales -/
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
open AntiWick.Infinite.Packet (Balanced paired Localized launch launch_localized scaled
  observable scaled_bound scaled_measurable scaled_invariant)
open NeutralPoint.Rod (label)
open TorusAtlas.Clip (encode)
set_option maxHeartbeats 2600000

def bare (P : Origin) (x : Point) : End :=
  compress J (spot (P.dilate h) β ρ w h t x)

def ideal (P : Origin) (x : Point) := P.score (value β ρ w 1 t x 0 1)

theorem scale_score (P : Origin) (x : Point) :
    (P.dilate h).score (value β ρ w h t x 0 1) = scaled (ideal β ρ w t P x) h := by
  rw [ideal,Origin.score,Origin.score,← orbit_scaled]
  apply congrArg orbit
  funext z
  simp only [Origin.dilate,scaled,value,SymbolMetric.metric,Real.sqrt_one,one_smul]

theorem bare_eq (P : Origin) (x : Point) :
    bare β ρ w h t P x = observable (ideal β ρ w t P x)
      (P.score_cont (value_cont _ _ _ _ _ _ _ _)).measurable
      (P.score_le (value_bounded β ρ w 1 t x 0 1).choose_spec)
      (P.score_inv (value_cont _ _ _ _ _ _ _ _)) h := by
  rw [bare,spot,Origin.reduce]
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  rw [observable,AntiWick.Infinite.physical_apply,AntiWick.Infinite.physical_apply]
  exact DFunLike.congr_fun (Plane.congr_op (scale_score β ρ w h t P x)) v.val

/-- The same neutral family works for every translated probe and every
fixed continuous origin in classical units. -/
theorem concentration {α : Labels} {ψ : ℝ → ↥neutral} (q : Localized α ψ)
    (P : Origin) (x : Point) :
    Tendsto (fun m : ℝ => ‖bare β ρ w m t P x (ψ m) -
      (ideal β ρ w t P x α : ℂ) • ψ m‖) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [bare_eq]
  apply Localized.limit
  · exact (P.score_cont (value_cont _ _ _ _ _ _ _ _)).continuousAt
  · exact q
#print axioms scale_score
#print axioms bare_eq
#print axioms concentration

end Rod

end ADM.Slice
