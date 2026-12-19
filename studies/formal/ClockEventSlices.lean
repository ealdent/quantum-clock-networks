import Formal.ClockEventCoin

/-!
On a slice with fixed device and reference entries the
residual is a sum of line maps, one per active selector.
This formula also includes all non-history vectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (f : Choice d → ℝ)
def onLine (i : Bool) (v : Choice d → ℂ) (q : Choice d) :=
  line (fun j => f (move i q j)) (fun j => v (move i q j)) (dialAt i q)
def slice (l : Flags) (v : Choice d → ℂ) (q : Choice d) :=
  enabled true l * onLine f true v q + enabled false l * onLine f false v q

omit [Fintype Y] in
theorem wire (i : Bool) (u : Space d X × Y → ℂ) (t : Space d X × Y) :
    let C := change (X:=X) (Y:=Y) i (Offset.flat d) (Meter.ket 0)
    dialTest f X Y (C u) t - C (dialTest f X Y u) t =
      enabled i t.1.2.1 * onLine f i (fiber u t.1.2 t.2) t.1.1 := by
  dsimp only
  have j : move i t.1.1 (dialAt i t.1.1) = t.1.1 := by cases i <;> rfl
  rw [test_value,varied,varied]
  by_cases k : Offset.ready i t.1.2.1
  · simp only [enabled,if_pos k,onLine,line,j,fiber,test_value,Complex.ofReal_sub,
      sub_mul,sum_sub_distrib,← mul_sum]
    split <;> ring
  simp [enabled,k]

theorem by_slice (u : Space d X × Y → ℂ) (m : Flags × Device d X) (y : Y) :
    fiber (residual L (dialTest f X Y) u) m y =
      (L.a:ℂ) • slice f m.1 (fiber u m y) := by
  funext q
  change residual L (dialTest f X Y) u ((q,m),y) = _
  rw [Tolerance.residual,residual_form L _ (test_sharp L f)]
  simp only [shiftPins,LinearMap.add_apply,map_add,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    Pi.add_apply,slice]
  have g := wire f true u ((q,m),y)
  have h := wire f false u ((q,m),y)
  dsimp only at g h
  linear_combination (L.a:ℂ)*g+(L.a:ℂ)*h

theorem lift_bound (b : ℝ) (p : ∀ l v, weight (slice f l v) ≤ b*weight v) :
    Witness.BoundedBy (residual L (dialTest f X Y)) (L.a^2*b) := by
  intro u
  rw [fiber_weight,fiber_weight u,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [by_slice]
  have s := mul_le_mul_of_nonneg_left (p m.1 (fiber u m y)) (sq_nonneg L.a)
  simpa only [weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum,Complex.normSq_ofReal,
    ← sq,mul_assoc] using s

end ClockNetwork.Event
