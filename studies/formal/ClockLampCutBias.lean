import Formal.ClockLampCutParity

/-!
The lamp alone cannot distinguish the twins. A single cut keeps
the signed difference of the two joint lamp-on probabilities in
its earlier group. The two orientations have opposite biases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}
open Stationary Reservoir
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)

def delta (R : Rule levels a A) :=
  LampDecision.diff (R.table b B P W.u) (R.table b B P W.v)

def bias (R : Rule levels a A) (θ : ℝ) :=
  ∑ i ∈ univ with R.time i < θ, delta B W R i

variable (s : SymmetricOp K)
include s

theorem blind (R : Rule levels a A) : ∑ i, delta B W R i = 0 := by
  simp only [delta,LampDecision.diff,sum_sub_distrib,Rule.column]
  exact sub_eq_zero.mpr ((W.equal.local_eq B s).1 _)

variable (p : Sharp P)
include p

theorem direct (R : Rule levels a A) (θ : ℝ) :
    accuracy B W R true θ = 1/2+bias B W R θ := by
  have h (i : A) :
      contribution (R.table b B P W.u) (R.table b B P W.v) (group R true θ) i =
      2*(if R.time i < θ then delta B W R i else 0) - delta B W R i := by
    rw [signed (R.row b B s p W.one) (R.row b B s p W.two)]
    unfold group policy delta
    split <;> simp
    ring
  rw [accuracy,success,LampCut.formula]
  simp only [h,sum_sub_distrib,← mul_sum,blind B W s,bias,Finset.sum_filter]
  ring

theorem reverse (R : Rule levels a A) (θ : ℝ) :
    accuracy B W R false θ = 1/2-bias B W R θ := by
  have v := other B W s p R true θ
  rw [direct B W s p,Bool.not_true] at v
  linarith

end ClockNetwork.LampCut
