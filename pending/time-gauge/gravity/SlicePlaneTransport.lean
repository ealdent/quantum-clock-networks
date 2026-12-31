import SlicePlaneRaw

/-! # Plane integration and exact restriction under physical evolution -/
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
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {A : Op E}

/-- Conjugating a weak average by operators independent of the integration
variable commutes with taking the average. -/
theorem Mean.sandwich (h : Mean F A) (L R : Op E) :
    Mean (fun t => L * F t * R) (L * A * R) := by
  intro u v
  simp only [ContinuousLinearMap.mul_apply]
  simpa only [adjoint_inner_left] using h ((L†) u) (R v)

theorem Mean.commutator (h : Mean F A) (B : Op E) (u v : E) :
    Arc (fun t => ⟪u,(F t * B - B * F t) v⟫_ℂ) ⟪u,(A * B - B * A) v⟫_ℂ := by
  have hr : Mean (fun t => F t * B) (A * B) := by
    simpa only [one_mul] using h.sandwich 1 B
  have hl : Mean (fun t => B * F t) (B * A) := by
    simpa only [mul_one] using h.sandwich B 1
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right]
  exact (hr u v).sub (hl u v)

def strip : Op Space :=
  view (pathFull β ρ w h) h (raw β ρ w h t) t

def wire (x : Point) : Op Space :=
  view (pathFull β ρ w h) h (line β ρ w h t x) t

theorem strip_mean (x : Point) :
    Mean (fun b => wire β ρ w h t (x + b • axis 1)) (strip β ρ w h t) :=
  (raw_mean β ρ w h t x).sandwich _ _

theorem wire_mean (x : Point) :
    Mean (fun b => evolvedFull β ρ w h t (x + b • axis 2) 0 1) (wire β ρ w h t x) :=
  (line_mean β ρ w h t x).sandwich _ _

/-- Each plane carries exactly the physical reading without leakage to
a different total momentum sector. -/
theorem strip_restrict (x : Point) (v : ↥neutral) :
    strip β ρ w h t v.val = (NeutralPoint.evolved β ρ w h t x 0 1 v).val := by
  rw [NeutralPoint.evolved,NeutralPoint.point_eq_average]
  simp only [strip,view,ContinuousLinearMap.mul_apply,NeutralPoint.pathFull_restrict]
  rw [← NeutralPoint.pathFull_restrict β ρ w h h⁻¹ 0 t v]
  rfl
#print axioms Mean.sandwich
#print axioms Mean.commutator
#print axioms strip_mean
#print axioms wire_mean
#print axioms strip_restrict

end Plane

end ADM.Slice
