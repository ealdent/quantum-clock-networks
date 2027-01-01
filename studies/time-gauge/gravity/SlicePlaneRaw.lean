import SlicePlaneQuantize
import SlicePlaneSymbol

/-! # The full invariant mean is reproduced on every parallel plane -/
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

theorem congr_op {f g : Labels → ℝ} {C D : ℝ}
    {hf : Measurable f} {hg : Measurable g} {hf' : ∀ y, |f y| ≤ C}
    {hg' : ∀ y, |g y| ≤ D} (he : f = g) :
    operator f hf hf' = operator g hg hg' := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [operator_inner,operator_inner,he]

theorem translated (x : Point) (j : I) (b : ℝ) (z : Labels) :
    value β ρ w h t x 0 1 (turn (AntiWick.Infinite.component j) b z) =
      value β ρ w h t (x + b • axis j) 0 1 z := by
  rw [value,metric_turn,value]
  exact eval_translate _ _ _

def line (x : Point) : Op Space :=
  operator (circle 2 (value β ρ w h t x 0 1))
    (circle_continuous _ (value_cont _ _ _ _ _ _ _ _)).measurable
    (circle_bound 2 (value_bounded β ρ w h t x 0 1).choose_spec)

def raw : Op Space :=
  operator (mean β ρ w h t 0 1)
    (mean_cont _ _ _ _ _ _ _).measurable
    (mean_bounded β ρ w h t 0 1).choose_spec

theorem line_mean (x : Point) :
    Mean (fun b => pointFull β ρ w h t (x + b • axis 2) 0 1)
      (line β ρ w h t x) := by
  have hq := quantize 2 (value_cont β ρ w h t x 0 1)
    (value_bounded β ρ w h t x 0 1).choose_spec
  refine (congrArg (fun R => Mean R (line β ρ w h t x)) ?_).mp hq
  funext b
  apply congr_op
  funext z
  exact translated β ρ w h t x 2 b z

theorem raw_mean (x : Point) :
    Mean (fun b => line β ρ w h t (x + b • axis 1)) (raw β ρ w h t) := by
  have hq := quantize 1 (circle_continuous 2 (value_cont β ρ w h t x 0 1))
    (circle_bound 2 (value_bounded β ρ w h t x 0 1).choose_spec)
  refine (congrArg₂ Mean ?_ ?_).mp hq
  · funext b
    apply congr_op
    funext z
    simp only [circle,turn_commute 2 1 _ b,translated β ρ w h t x 1 b]
  · apply congr_op
    exact NeutralPoint.plane β ρ w h t x
#print axioms congr_op
#print axioms translated
#print axioms line_mean
#print axioms raw_mean

end Plane

end ADM.Slice
