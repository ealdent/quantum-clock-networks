import Formal.ClockToleranceProjection

/-!
The two retained output amplitudes are proportional
to the differences of the three average responses.
Their cost bounds every invariant sharp test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (e : Apparatus.Effect T)
variable (r : Y → ℂ) (h : weight r = 1) (p : Choice d)

def price (q : ℝ) := 2*n d*(gain L)^2*q

include d2 t e
theorem center :
    (component L T r p p).re =
      -(2*n d*gain L)*(outcome L T r p - nearAvg p (outcome L T r)) := by
  rw [even_entry d2 L T t e r p p (by simp [adjacent]),at_hit,
    ← total_sides d2]
  ring

theorem outer_sum :
    remote p (fun q => (component L T r p q).re) =
    2*(n d)^2*gain L*(nearAvg p (outcome L T r) - farAvg p (outcome L T r)) := by
  have g : remote p (fun q => (component L T r p q).re) =
      remote p (atEven L (outcome L T r) p) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      even_entry d2 L T t e r p (i,j) (by simp [adjacent,in_rest.mp hi,in_rest.mp hj])
  rw [g,all_double,← total_sides d2,← total_remote d2]
  ring

include h in
theorem necessary {b : ℝ} (v : Witness.BoundedBy (residual L T) b) :
    price L (spend p (outcome L T r)) ≤ b := by
  have z := (projected p (component L T r p)).trans
    (mul_le_mul_of_nonneg_left (bessel L T r h p v) (sq_nonneg _))
  rw [center d2 L T t e,outer_sum d2 L T t e] at z
  have a := positive_n d2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(n d)^3)
  unfold price spend disk
  linear_combination z

end ClockNetwork.Tolerance
