import Formal.ClockHiddenBitClock

/-!
A reader supplied with an independent reference of zero energy variance
gives the same yes probability on both inputs. The reference may have
arbitrary degeneracies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {F K : Operator X} {e t : ℝ}

open Challenge Witness
variable {u v : X → ℂ} (D : Reader H Y)

theorem Same.sharp (h : Same H u v) (s : SymmetricOp H) (z : D.r.variance = 0) :
    D.yes u = D.yes v := by
  let V := Universal.tensor X D.r.state
  have g (x : X → ℂ) : weight (V x) = weight x := by
    change weight (product x D.r.state) = _
    rw [mass_product,D.r.normalized,mul_one]
  have r : D.r.realizes H (pullback V D.T) := by
    refine ⟨D.T,D.effect,D.conserve,fun x => ?_⟩
    rw [mean,mean,pull_form]
    rfl
  have k := h _ (Apparatus.stationary D.r H _ s (pulled_effect V D.T g D.effect).herm r z)
  rw [pull_form,pull_form] at k
  exact congrArg Complex.re k

theorem Same.lottery (h : Same H u v) (s : SymmetricOp H)
    {Y : I → Type} [∀ i, Fintype (Y i)] (R : ∀ i, Reader H (Y i))
    (z : ∀ i, (R i).r.variance = 0) (p : I → ℝ) :
    (∑ i, p i * (R i).yes u) = ∑ i, p i * (R i).yes v :=
  sum_congr rfl fun i _ => congrArg (p i * ·) (h.sharp (R i) s (z i))

namespace Twins
variable (W : Twins F K P e)

theorem on : mean P W.u = 1 := by
  rw [mean,W.yes,dot_self,W.one,Complex.ofReal_re]

theorem off : mean P W.v = 0 := by
  simp [mean,W.no,dot]

theorem barrier {f : (X → ℂ) → ℝ} (h : f W.u = f W.v) {ε : ℝ}
    (x : |f W.u - mean P W.u| ≤ ε * weight W.u)
    (y : |f W.v - mean P W.v| ≤ ε * weight W.v) : 1/2 ≤ ε := by
  rw [W.on,W.one,h] at x
  rw [W.off,W.two] at y
  linarith only [(abs_le.mp x).1,(abs_le.mp y).2]

end Twins

end ClockNetwork.HiddenBit
