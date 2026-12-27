import Formal.ClockToleranceReady

/-!
Only the private means fail to commute with the randomized
detector. Each input amplitude is multiplied by a probability
difference before summing on one wire.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (S : Scheme (n d)) (p : Choice d)
def enabled (i : Bool) (l : Flags) : ℂ := if Offset.ready i l then 1 else 0
theorem enabled_small (i : Bool) (l : Flags) :
    Complex.normSq (enabled i l) ≤ 1 := by rw [enabled];split <;> simp

def fiber (u : Space d X × Y → ℂ) (m : Flags × Device d X) (y : Y) (q : Choice d) :=
  u ((q,m),y)
def along (i : Bool) (v : Choice d → ℂ) (q : Choice d) :=
  ∑ z, ((answerOf S p (move i q z)-answerOf S p q:ℝ):ℂ) * v (move i q z)

omit [Fintype Y] in
theorem one_wire (i : Bool) (u : Space d X × Y → ℂ) (t : Space d X × Y) :
    let C := change (X:=X) (Y:=Y) i (Offset.flat d) (Meter.ket 0)
    detector S p X Y (C u) t - C (detector S p X Y u) t =
      1/(d:ℂ)*enabled i t.1.2.1 * along S p i (fiber u t.1.2 t.2) t.1.1 := by
  dsimp only
  rw [on_input,varied,varied]
  by_cases k : Offset.ready i t.1.2.1
  · simp only [enabled,if_pos k,along,fiber,on_input,Complex.ofReal_sub,
      sub_mul,sum_sub_distrib,← mul_sum]
    split <;> ring
  simp [enabled,k]

def output (a b : ℂ) (v : Choice d → ℂ) (q : Choice d) :=
  a*along S p true v q + b*along S p false v q

variable (L : Model d X Y)
theorem output_eq (u : Space d X × Y → ℂ) (t : Space d X × Y) :
    residual L (detector S p X Y) u t =
      (gain L:ℂ)*output S p (enabled true t.1.2.1) (enabled false t.1.2.1)
        (fiber u t.1.2 t.2) t.1.1 := by
  rw [residual,residual_form L _ (sharp S p L)]
  simp only [shiftPins,LinearMap.add_apply,map_add,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    Pi.add_apply,output,gain,Complex.ofReal_div,Complex.ofReal_natCast]
  have g := one_wire S p true u t
  have h := one_wire S p false u t
  dsimp only at g h
  linear_combination (L.a:ℂ)*g+(L.a:ℂ)*h

end ClockNetwork.Tolerance
