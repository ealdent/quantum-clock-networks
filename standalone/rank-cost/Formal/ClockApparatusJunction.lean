import Formal.ClockApparatusTerminal

/-!
Two side differences and the write gate are the only
parts of the common constraint that connect these probes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset Selection
variable (A B : Family (ZMod d) X) (i : ZMod d) (g : ℝ)
variable (v w : Flag.Window d → ℂ)
def jump := layer A B i v true - Offset.write (offsets A B) (layer A B i v false)

theorem fixed_left : first A 0 (layer A B i v false) = layer A B i v false := by
  rw [layer,first,spectator,first_moves,add_zero]

theorem fixed_right : second B 0 (layer A B i v false) = layer A B i v false := by
  rw [layer,second,spectator,second_moves,sub_zero]

theorem junction :
    dot (tests A B (terminal A B i g v)) (tests A B (terminal A B i 0 w)) =
    2*(1-g:ℂ)*dot (layer A B i v false) (layer A B i w false) +
      dot (jump A B i v) (jump A B i w) := by
  let f (h : ℝ) (u : Flag.Window d → ℂ) (p : Choice d) :=
    Offset.residual A B p (row (terminal A B i h u) p)
  have t : dot (tests A B (terminal A B i g v)) (tests A B (terminal A B i 0 w)) =
      ∑ p, ∑ l, dot (f g v p l) (f 0 w p l) := by
    rw [dot,Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [t,sum_eq_single (0,0)]
  · have zero (u : Device d X → ℂ) : dot 0 u = 0 ∧ dot u 0 = 0 := by simp [dot]
    rw [rule_sum]
    simp [f,Offset.residual,terminal_row,Offset.start,both,onlyA,onlyB,stored,branch,
      fixed_left,fixed_right,(zero _).1,(zero _).2,dot_sub_l,dot_scale_l,jump,-Complex.coe_smul]
    ring
  · intro p _ e
    refine sum_eq_zero fun l _ => ?_
    have r : f g v p l = 0 := by
      cases l <;> simp [f,Offset.residual,terminal_row,e,dot]
    rw [r]
    simp [dot]
  simp

end ClockNetwork.Apparatus
