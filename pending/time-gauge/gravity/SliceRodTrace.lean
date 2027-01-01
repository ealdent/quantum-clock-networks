import SliceRodAngular

/-! # Plane integration with an origin chosen by the gravitational state -/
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
variable (P : Origin) {f : Labels → ℝ} {C : ℝ}
open AntiWick.Infinite.Packet (turn_commute)
open ContinuousLinearMap
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

def spot (x : Point) : Op Space :=
  P.weigh (value β ρ w h t x 0 1) (value_cont _ _ _ _ _ _ _ _)
    (value_bounded β ρ w h t x 0 1).choose_spec

def traceLine (x : Point) : Op Space :=
  P.weigh (circle 2 (value β ρ w h t x 0 1))
    (circle_continuous _ (value_cont _ _ _ _ _ _ _ _))
    (circle_bound 2 (value_bounded β ρ w h t x 0 1).choose_spec)

def overall : Op Space :=
  P.weigh (mean β ρ w h t 0 1) (NeutralPoint.mean_cont _ _ _ _ _ _ _)
    (NeutralPoint.mean_bounded β ρ w h t 0 1).choose_spec

theorem line_mean (x : Point) :
    Mean (fun b => spot P β ρ w h t (x + b • axis 2))
      (traceLine P β ρ w h t x) := by
  have hq := P.angular 2 (value_cont β ρ w h t x 0 1)
    (value_bounded β ρ w h t x 0 1).choose_spec
  refine (congrArg (fun R => Mean R (traceLine P β ρ w h t x)) ?_).mp hq
  funext b
  apply P.weigh_congr
  funext z
  exact Plane.translated β ρ w h t x 2 b z

theorem raw_mean (x : Point) :
    Mean (fun b => traceLine P β ρ w h t (x + b • axis 1)) (overall P β ρ w h t) := by
  have hq := P.angular 1 (circle_continuous 2 (value_cont β ρ w h t x 0 1))
    (circle_bound 2 (value_bounded β ρ w h t x 0 1).choose_spec)
  refine (congrArg₂ Mean ?_ ?_).mp hq
  · funext b
    apply P.weigh_congr
    funext z
    simp only [around,circle,turn_commute 2 1 _ b,Plane.translated β ρ w h t x 1 b]
  · apply P.weigh_congr
    exact NeutralPoint.plane β ρ w h t x
#print axioms line_mean
#print axioms raw_mean

end Rod

end ADM.Slice
