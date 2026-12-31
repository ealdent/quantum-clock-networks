import SliceRodSelect

/-! # One input detects arbitrary normalized references at distinct epochs -/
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
set_option maxRecDepth 4200

/-- Pick the physical input first. Each origin density and each plane
may be chosen afterwards, with independent choices at the two times. -/
theorem both (q : Response (fun t x => evolved β ρ w h t x 0 1) k D)
    (hr : |r| ≤ D) (ht : |t| ≤ D) (hne : t ≠ r) :
    ∃ v : ↥neutral, ‖v‖ = 1 ∧ ∀ (P Q : Origin) (b e : ℝ),
      ∃ x y : X, x 0 = b ∧ y 0 = e ∧ k/2 * |t-r| <
        ‖⟪v,(reading P β ρ w h r x * reading Q β ρ w h t y -
          reading Q β ρ w h t y * reading P β ρ w h r x) v⟫_ℂ‖ := by
  have hlt : k/2 * |t-r| < k * |t-r| :=
    mul_lt_mul_of_pos_right (half_lt_self q.pos) (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hk := q.pos
  have hu : k * |t-r| ≤ ‖LocalForm.metric β ρ w h r * LocalForm.metric β ρ w h t -
      LocalForm.metric β ρ w h t * LocalForm.metric β ρ w h r‖ :=
    q.lower r t hr ht 0 0
  obtain ⟨v,hv,hc⟩ := unit_test (R:=k/2*|t-r|) (LocalForm.metric_self β ρ w h r)
    (LocalForm.metric_self β ρ w h t) (by positivity) (hlt.trans_le hu)
  refine ⟨v,hv,?_⟩
  intro P Q b e
  obtain ⟨x,hx,hs⟩ := select P β ρ w h r b _ v hc
  rw [swap] at hs
  obtain ⟨y,hy,hf⟩ := select Q β ρ w h t e _ v hs
  exact ⟨x,y,hx,hy,by rwa [swap]⟩
#print axioms both

end Rod

end ADM.Slice
