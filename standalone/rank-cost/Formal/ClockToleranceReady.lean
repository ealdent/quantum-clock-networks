import Formal.ClockToleranceDetector

/-!
Write a private change in coordinates. A uniform
source contributes the row or column mean. Its difference
from the sharp baseline adds a diagonal term.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (i : Bool)
def move (p : Choice d) (z : ZMod d) := arrange i z (dialAt (!i) p)
theorem flat_mean (u : Source d) (x : ZMod d) :
    pin (Offset.flat d) u x = u x - (1/(d:ℂ))*∑ z, u z := by
  rw [Offset.pin,LinearMap.sub_apply,Module.End.one_apply,Selection.outer_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,dot]
  simp only [Offset.flat,amp_real,← mul_sum]
  rw [mul_right_comm,amp_norm]

theorem wire_entry (φ : Source d) (h : weight φ = 1)
    (u : Space d X → ℂ) (t : Space d X) :
    sourceTerm i φ u t =
    if Offset.ready i t.2.1 then
      pin φ (fun z => u (move i t.1 z,t.2)) (dialAt i t.1) else 0 := by
  rw [wire_action φ h]
  cases i <;> rfl

omit [Fintype Y] in
theorem varied (u : Space d X × Y → ℂ) (t : Space d X × Y) :
    change i (Offset.flat d) (Meter.ket 0) u t =
      if Offset.ready i t.1.2.1 then
        (if dialAt i t.1.1 = 0 then u t else 0) -
          (1/(d:ℂ))*∑ z, u ((move i t.1.1 z,t.1.2),t.2)
      else 0 := by
  rw [change,left_op,LinearMap.sub_apply,Pi.sub_apply,wire_entry i _ flat_unit,
    wire_entry i _ (ket_unit _),flat_mean,pin_component]
  unfold move
  rw [at_both]
  split_ifs <;> ring

end ClockNetwork.Tolerance
