import Formal.ClockGuessBalanced

/-!
The fringe reads exactly one of the conjugate modes. For a
preparation with unknown direction, test the stronger component.
The energy variance required of an imitation is still positive.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout
variable (b : Bool) (e : (n:ZMod q) ≠ 0) (p : ℝ)
theorem wrong_fringe :
    fringe b e (joint (!b) n q) = 0 := by
  have z (x : Basis n q) : dot (modes b e).h (joint (!b) n q x) = 0 := by
    change dot (travel b n q) (share (modes (!b) e).g (modes (!b) e).h x) = _
    rw [express,linear_dot]
    dsimp only [modes]
    rw [opposite b e,show dot (travel b n q) (rest n q) = 0 from disjoint (modes b e)]
    ring
  simp [fringe,response,z]

theorem mixed_signal :
    p*fringe b e (joint false n q)+(1-p)*fringe b e (joint true n q)
      = fraction p b * amplitude n := by
  have a := wrong_fringe b e
  cases b <;> simp only [Bool.not_false,Bool.not_true] at a <;>
    rw [a,exact_fringe] <;> simp [fraction]

include e in
theorem mixed_width :
    p*widthSq (2+spacing n) (joint false n q) +
      (1-p)*widthSq (2+spacing n) (joint true n q) = 0 := by
  rw [(coherent_test false e).2.1,(coherent_test true e).2.1]
  ring

theorem mixed_cost {I : Type} [Fintype I] (w : I → Twin (Basis n q)) (E : ℝ)
    (s : Separable w) (u : ∑ i, mass (w i) = 1)
    (a : ∑ i, fringe b e (w i) =
      p*fringe b e (joint false n q)+(1-p)*fringe b e (joint true n q)) :
    (spacing n * fraction p b)^2 * visibility n / 4 ≤ ∑ i, widthSq E (w i) := by
  have k := separable_width b e E w s u
  rw [a,mixed_signal,← mul_assoc,mul_pow,amplitude_sq] at k
  linarith

end ClockNetwork.Resonance
