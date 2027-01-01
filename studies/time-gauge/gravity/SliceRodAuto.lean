import SliceRodShift

/-! # A strictly positive origin density from the same metric component -/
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

abbrev body (z : Labels) := SymbolMetric.metric β ρ w h t z 0 1

theorem body_rot : Equivariant (body β ρ w h t) := by
  intro j τ z
  exact congrArg (fun q : Tensor R => q 0 1) (metric_turn β ρ w h t j τ z)

def sensitivity := (1 + 2*|(value_bounded β ρ w h t 0 0 1).choose|)⁻¹

theorem sensitivity_pos : 0 < sensitivity β ρ w h t := by
  unfold sensitivity
  positivity

def response (z : Labels) :=
  1 + sensitivity β ρ w h t *
    (value β ρ w h t 0 0 1 z - mean β ρ w h t 0 1 z)

theorem response_bound (z : Labels) :
    0 < response β ρ w h t z ∧ response β ρ w h t z < 2 := by
  have h₀ := (value_bounded β ρ w h t 0 0 1).choose_spec
  have h₁ := orbit_bound h₀ z
  rw [orbit_value] at h₁
  let B := (value_bounded β ρ w h t 0 0 1).choose
  have h₂ : |value β ρ w h t 0 0 1 z - mean β ρ w h t 0 1 z| < 1+2*|B| := by
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    linarith only [h₀ z,h₁,le_abs_self B]
  have h₃ : |sensitivity β ρ w h t *
      (value β ρ w h t 0 0 1 z - mean β ρ w h t 0 1 z)| < 1 := by
    rw [abs_mul,abs_of_pos (sensitivity_pos _ _ _ _ _),sensitivity,
      inv_mul_lt_iff₀ (by positivity),mul_one]
    exact h₂
  unfold response
  constructor <;> linarith only [(abs_lt.mp h₃).1,(abs_lt.mp h₃).2]

def auto : Origin where
  p := response β ρ w h t
  cont := continuous_const.add (continuous_const.mul
    ((value_cont _ _ _ _ _ _ _ _).sub (mean_cont _ _ _ _ _ _ _)))
  price := 2
  bound z := by
    obtain ⟨ha,hb⟩ := response_bound β ρ w h t z
    exact (abs_of_pos ha).trans_le hb.le
  pos z := (response_bound β ρ w h t z).1.le
  norm := norm_density (body_rot β ρ w h t) _

theorem auto_score (x : Point) (z : Labels) :
    (auto β ρ w h t).score (value β ρ w h t x 0 1) z =
      correlate (sensitivity β ρ w h t) (body β ρ w h t z) x :=
  score_density (body_rot β ρ w h t) _ x z
#print axioms body_rot
#print axioms sensitivity_pos
#print axioms response_bound
#print axioms auto_score

end Rod

end ADM.Slice
