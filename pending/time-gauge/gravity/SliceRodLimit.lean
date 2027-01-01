import SliceRodBare

/-! # A spatial contrast that survives the small-Planck limit -/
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

abbrev anchor := auto β ρ w 1 t

abbrev center := label β ρ a 1

def reference (a : ℝ) (m : ℝ) : ↥neutral :=
  launch (center (a:=a) β ρ) (label_balanced β ρ a) m

def deltaRead (m : ℝ) : End :=
  bare β ρ w m t (anchor β ρ w t) 0 -
    bare β ρ w m t (anchor β ρ w t) (π • axis 2)

def limitGap : ℝ :=
  ideal β ρ w t (anchor β ρ w t) 0 (center (a:=a) β ρ) -
    ideal β ρ w t (anchor β ρ w t) (π • axis 2) (center (a:=a) β ρ)

theorem gap_pos : 0 < limitGap β ρ w t := by
  rw [limitGap,sub_pos,ideal,ideal,anchor,auto_score,auto_score]
  apply strict (sensitivity_pos _ _ _ _ _)
  change value β ρ w 1 t (π • axis 2) 0 1 (label β ρ a 1) ≠
    value β ρ w 1 t 0 0 1 (label β ρ a 1)
  apply ne_of_lt
  apply sub_pos.mp
  rw [NeutralPoint.spatial_contrast β ρ w one_pos]
  have ha := NeutralPoint.Rod.amp_pos w.pos
  positivity

theorem reference_unit (m : ℝ) (hm : 0 < m) :
    ‖reference β ρ a m‖ = 1 :=
  (launch_localized (label_balanced β ρ a)).unit m hm

theorem concentrate_gap :
    Tendsto (fun m : ℝ => ‖deltaRead β ρ w t m (reference β ρ a m) -
      (limitGap β ρ w t : ℂ) • reference β ρ a m‖) (𝓝[>] 0) (𝓝 0) := by
  have hg := concentration β ρ w t (launch_localized (label_balanced β ρ a))
    (anchor β ρ w t)
  have hp := (hg 0).add (hg (π • axis 2))
  rw [add_zero] at hp
  apply squeeze_zero (fun _ => norm_nonneg _) _ hp
  intro m
  rw [deltaRead,limitGap,Complex.ofReal_sub,sub_smul,sub_apply,sub_sub_sub_comm]
  exact norm_sub_le _ _
#print axioms gap_pos
#print axioms reference_unit
#print axioms concentrate_gap

end Rod

end ADM.Slice
