import SliceRodTrace

/-! # Every normalized gravitational origin reproduces the physical reading on all planes -/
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

/-- Weighted meter as seen on physical inputs. -/
def reading (x : Point) : End :=
  compress J (view (pathFull β ρ w h) h (spot P β ρ w h t x) t)

def loop (x : Point) : End :=
  compress J (view (pathFull β ρ w h) h (traceLine P β ρ w h t x) t)

theorem reading_self (x : Point) : IsSelfAdjoint (reading P β ρ w h t x) :=
  compress_selfAdjoint J (view_selfAdjoint _ _ (operator_selfAdjoint _ _ _) _)

theorem full_reduce :
    compress J (overall P β ρ w h t) = NeutralPoint.averaged β ρ w h t 0 1 := by
  have hn := NeutralPoint.mean_invariant β ρ w h t 0 1
  unfold overall Origin.weigh NeutralPoint.averaged
  refine NeutralPoint.orbit_compress (P.cont.mul
    (NeutralPoint.mean_cont β ρ w h t 0 1)) _ _ _ _ ?_
  exact P.unchanged hn

theorem reduced :
    compress J (view (pathFull β ρ w h) h (overall P β ρ w h t) t) =
      LocalForm.metric β ρ w h t := by
  rw [NeutralPoint.compress_view (Quantum.Sharp.Free.path β ρ w h) _ J
    (fun _ _ => rfl),full_reduce,LocalForm.metric,evolved,point_eq_average]

theorem loop_mean (x : Point) :
    Mean (fun b => reading P β ρ w h t (x + b • axis 2)) (loop P β ρ w h t x) :=
  on_physical ((line_mean P β ρ w h t x).sandwich _ _)

theorem physical_plane (x : Point) :
    Mean (fun b => loop P β ρ w h t (x + b • axis 1))
      (LocalForm.metric β ρ w h t) := by
  rw [← reduced P β ρ w h t]
  exact on_physical ((raw_mean P β ρ w h t x).sandwich _ _)
#print axioms reading_self
#print axioms full_reduce
#print axioms reduced
#print axioms loop_mean
#print axioms physical_plane

end Rod

end ADM.Slice
