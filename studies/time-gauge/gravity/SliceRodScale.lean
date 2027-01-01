import SliceRodPrepare
import SliceRodVariation
import TorusPacket

/-! # A verified relative contrast and a balanced preparation for the small-Planck limit -/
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

theorem metric_contrast (hh : 0 < h) :
    (⟪prepared β ρ w h t,reading (auto β ρ w h t) β ρ w h t
      (π • axis 2) (prepared β ρ w h t)⟫_ℂ).re <
    (⟪prepared β ρ w h t,reading (auto β ρ w h t) β ρ w h t
      0 (prepared β ρ w h t)⟫_ℂ).re := by
  rw [prepared_read,prepared_read]
  obtain ⟨z,hz⟩ := NeutralPoint.spatial_variation_fixed β ρ w hh
  exact gap_of_variation β ρ w h t ⟨z,(hz t).ne⟩

theorem label_balanced (a : ℝ) : Balanced (label β ρ a 1) := by
  intro j
  have he : paired (label β ρ a 1) j = fun _ => 0 := by
    funext i
    simp [paired,label,encode,TorusAtlas.Clip.pi,Complex.sq_norm,Complex.normSq_apply,neg_div]
  rw [he]
  exact hasSum_zero

/-- Scaling the phase coordinates keeps the same classical rule at
every quantum resolution. -/
theorem circle_scaled (j : I) (f : Labels → ℝ) (h : ℝ) :
    circle j (scaled f h) = scaled (circle j f) h := by
  funext z
  have he (b : ℝ) : Real.sqrt h • turn (AntiWick.Infinite.component j) b z =
      turn (AntiWick.Infinite.component j) b (Real.sqrt h • z) := by
    funext i
    simp only [Pi.smul_apply,turn,mul_smul_comm]
  simp only [circle,scaled,he]

theorem orbit_scaled (f : Labels → ℝ) (h : ℝ) :
    orbit (scaled f h) = scaled (orbit f) h := by
  simp only [orbit,circle_scaled]

def Origin.dilate (P : Origin) (h : ℝ) : Origin where
  p := scaled P.p h
  cont := P.cont.comp (continuous_const.smul continuous_id)
  price := P.price
  bound := scaled_bound P.bound h
  pos := fun _ => P.pos _
  norm z := by rw [orbit_scaled,scaled,P.norm]
#print axioms metric_contrast
#print axioms label_balanced
#print axioms circle_scaled
#print axioms orbit_scaled

end Rod

end ADM.Slice
