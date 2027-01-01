import SliceLocalFormMetric
import SlicePlaneGap
import SlicePlaneSignal

/-! # An exact response between widely separated three-dimensional smearings -/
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

open LocalForm (metric)
variable {Y Z : Op Space} {f g : ℝ → ℝ} {b d e : ℝ}

theorem Reads.act (hf : Slab f b d) (hy : Reads β ρ w h t f Y) (v : ↥neutral) :
    Y (J v) = J (LocalForm.metric β ρ w h t v) := by
  rw [hy.identify hf]
  exact strip_restrict β ρ w h t 0 v

/-- The original products, on each physical input, coincide with products
of physical observables. No projection or averaging of the intermediate state. -/
theorem Reads.product (hf : Slab f b d) (hg : Slab g (b+π) e)
    (hy : Reads β ρ w h r f Y) (hz : Reads β ρ w h t g Z) (v : ↥neutral) :
    (Y*Z-Z*Y) (J v) = J ((LocalForm.metric β ρ w h r * LocalForm.metric β ρ w h t -
      LocalForm.metric β ρ w h t * LocalForm.metric β ρ w h r) v) := by
  simp only [sub_apply,mul_apply,hy.act hf,hz.act hg,map_sub]

set_option maxRecDepth 4600 in
theorem Reads.lower (hf : Slab f b d) (hg : Slab g (b+π) e)
    (hy : Reads β ρ w h r f Y) (hz : Reads β ρ w h t g Z)
    (q : Response (fun t x => evolved β ρ w h t x 0 1) C D)
    (hr : |r| ≤ D) (ht : |t| ≤ D) (hne : t ≠ r) :
    ∃ v : ↥neutral, ‖v‖ = 1 ∧
      C/2*|t-r| < ‖⟪J v,(Y*Z-Z*Y) (J v)⟫_ℂ‖ := by
  have hlt : C/2 * |t-r| < C * |t-r| :=
    mul_lt_mul_of_pos_right (half_lt_self q.pos) (abs_pos.mpr (sub_ne_zero.mpr hne))
  have ha (u : ℝ) : IsSelfAdjoint (evolved β ρ w h u 0 0 1) := by
    rw [← evolvedFull_compress]
    exact compress_selfAdjoint J (evolvedFull_selfAdjoint _ _ _ _ _ _ _ _)
  have hu := q.lower r t hr ht 0 0
  simp only at hu
  have hc := q.pos
  obtain ⟨v,hv,he⟩ := unit_test (R:=C/2*|t-r|) (ha r) (ha t) (by positivity)
    (hlt.trans_le hu)
  refine ⟨v,hv,?_⟩
  rw [hy.product hf hg hz,(J).inner_map_map]
  exact he
#print axioms Reads.act
#print axioms Reads.product
#print axioms Reads.lower

end Plane

end ADM.Slice
