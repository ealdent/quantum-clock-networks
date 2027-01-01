import SlicePlaneSeparation
import VariationCell

/-! # A gravitationally weighted spatial origin on the residual translation orbit -/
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

/-- A positive normalized density for the residual origin, relative
to Haar measure on the orbit of each gravitational label. It can depend on
the entire label. Time dependence is allowed by taking a family. -/
structure Origin where
  p : Labels → ℝ
  cont : Continuous p
  price : ℝ
  bound : ∀ z, |p z| ≤ price
  pos : ∀ z, 0 ≤ p z
  norm : ∀ z, orbit p z = 1

variable (P : Origin)

def Origin.weigh (f : Labels → ℝ) (hf : Continuous f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    Op Space :=
  operator (fun z => P.p z * f z) (P.cont.mul hf).measurable (C:=P.price*C)
    (fun z => by
      rw [abs_mul]
      exact mul_le_mul (P.bound z) (hb z) (abs_nonneg _) ((abs_nonneg _).trans (P.bound z)))

def Origin.score (f : Labels → ℝ) := orbit (fun z => P.p z * f z)

variable {f : Labels → ℝ} {C : ℝ}

theorem Origin.score_cont (hf : Continuous f) : Continuous (P.score f) :=
  orbit_continuous (P.cont.mul hf)

theorem Origin.score_inv (hf : Continuous f) (j : I) :
    AntiWick.Invariant (AntiWick.Infinite.component j) (P.score f) :=
  orbit_invariant (P.cont.mul hf) j

theorem Origin.score_le (hb : ∀ z, |f z| ≤ C) (z : Labels) :
    |P.score f z| ≤ P.price*C :=
  orbit_bound (fun y => by
    rw [abs_mul]
    exact mul_le_mul (P.bound y) (hb y) (abs_nonneg _) ((abs_nonneg _).trans (P.bound y))) z

/-- The compressed weighted operator is the physical quantization
of a genuinely invariant symbol, even on orbits with stabilizers. -/
theorem Origin.reduce (hf : Continuous f) (hb : ∀ z, |f z| ≤ C) :
    compress J (P.weigh f hf hb) =
      AntiWick.Infinite.physical (P.score f) (P.score_cont hf).measurable
        (P.score_le hb) (P.score_inv hf) :=
  NeutralPoint.orbit_compress (P.cont.mul hf) _ _ _ _ rfl
#print axioms Origin.score_cont
#print axioms Origin.score_inv
#print axioms Origin.score_le
#print axioms Origin.reduce

end Rod

end ADM.Slice
