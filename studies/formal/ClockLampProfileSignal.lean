import Formal.ClockLampProfilePlace
import Formal.ClockLampProfileAllocate

/-!
The difference in the two joint lamp-on probabilities is
a probability weight times a response at the selected time.
Bound the change separately in each row before reallocating.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

def signal (a t : ℝ) :=
  mean P (Stationary.flow B a b t W.u) - mean P (Stationary.flow B a b t W.v)

theorem factor (i : A) :
    LampCut.delta B W R i = R.prob i * signal B W a (R.time i) := by
  simp only [LampCut.delta,LampDecision.diff,Rule.table,choice,if_true,signal,mul_sub]

def row (t : A × J → ℝ) (j : J) (i : A) := R.prob i * signal B W a (t (i,j))

variable (s : SymmetricOp K) (p : Sharp P)
include s p

omit [Fintype J] in
theorem stable {t : A × J → ℝ} (q : Hits R ε t) (e : 0 < ε) (j : J) (i : A) :
    |row B W R t j i - LampCut.delta B W R i| ≤ R.prob i * (2*ε) := by
  have x := abs_le.mp (LampOrder.conditional B s (yes_effect p) b W.one e (q i j))
  have y := abs_le.mp (LampOrder.conditional B s (yes_effect p) b W.two e (q i j))
  rw [row,factor,← mul_sub,abs_mul,abs_of_pos (R.positive i)]
  refine mul_le_mul_of_nonneg_left ?_ (R.positive i).le
  unfold signal
  exact abs_le.mpr ⟨by linarith only [x.1,y.2],by linarith only [x.2,y.1]⟩

end ClockNetwork.LampProfile
