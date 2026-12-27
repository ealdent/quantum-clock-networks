import Formal.ClockApparatusAction

/-!
The four propagation edges see only the idle block of
the local vector. All dials have zero setting on the probes.
Each side contributes half the idle overlap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset
open scoped ComplexConjugate

def idlePart (v : Flag.Window d → ℂ) (j : ZMod d) := v (false,j)
def link (v w : Flag.Window d → ℂ) := dot (idlePart v) (idlePart w)

variable (A B : Family (ZMod d) X) (v w : Flag.Window d → ℂ)

theorem first_fixed :
    first A 0 (segment A B v false) = segment A B v false := by
  rw [segment,map_smul,first,spectator,first_moves,add_zero]

theorem second_fixed :
    second B 0 (segment A B v false) = segment A B v false := by
  rw [segment,map_smul,second,spectator,second_moves,sub_zero]

theorem segment_dot :
    dot (segment A B v false) (segment A B w false) = link v w / 2 := by
  rw [segment,segment,Selection.dot_scale_l,Selection.dot_scale_r,amp_real,
    ← mul_assoc,amp_norm,product_dot,Family.orth,if_pos rfl]
  change 1/((2:ℕ):ℂ)*(1*link v w) = _
  push_cast
  ring

theorem private_zero (i : Bool) (P : Operator (ZMod d)) :
    dot (localTests i P (probe A B false v)) (localTests i P (probe A B true w)) = 0 := by
  refine sum_eq_zero fun t _ => ?_
  rcases t with ⟨l,y,z,x⟩
  have f (s : Bool) (u : Flag.Window d → ℂ) (h : (l.1 != l.2.1) ≠ s) :
      port (probe A B s u) i l y z = 0 := by
    funext j
    simp [port,probe,selected,h]
  by_cases h : (l.1 != l.2.1) = false
  · have r : (l.1 != l.2.1) ≠ true := by simp [h]
    simp [localTests,f _ w r]
  simp [localTests,f _ v h]

end ClockNetwork.Apparatus
