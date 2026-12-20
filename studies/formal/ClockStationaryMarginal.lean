import Formal.ClockStationaryEnergy

/-!
Sum over every partner energy, retaining multiplicities.
The local probability on a globally stationary state cannot reveal
a difference between two effects agreeing on stationary inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Selection Witness Reservoir
variable {R : Operator Y} {z : ℝ} {M N : Operator X}

theorem partner_sum [DecidableEq I] (D : Reservoir.Basis R I) (u v : X × Y → ℂ) :
    dot u v = ∑ i, dot (condition (D.vec i) u) (condition (D.vec i) v) := by
  rw [dot,Fintype.sum_prod_type]
  simp only [dot]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ =>
    (Reservoir.parseval D (fun y => u (x,y)) (fun y => v (x,y))).symm

theorem reduced [DecidableEq I] (D : Reservoir.Basis R I) (M : Operator X)
    (u : X × Y → ℂ) :
    mean (joined M (0 : Operator Y)) u = ∑ i, mean M (condition (D.vec i) u) := by
  rw [mean,partner_sum D]
  simp only [left,mean,Complex.re_sum]

theorem marginal (h : restricted H M N) (r : SymmetricOp R)
    {u : X × Y → ℂ} (e : Eigen (joined H R) z u) :
    mean (joined N 0) u = mean (joined M 0) u := by
  let D := Reservoir.energyBasis r
  rw [reduced D,reduced D]
  exact sum_congr rfl fun i _ => one_outcome h r e (D.eigen i)

end ClockNetwork.Stationary
