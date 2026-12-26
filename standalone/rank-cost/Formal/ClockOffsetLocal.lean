import Formal.ClockOffsetNondemolition

/-!
A setting at either bank adds a relative phase using
only that bank. A positive setting on the first side and
a negative one on the second encode their difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Witness
variable (A B : Family (ZMod d) X) (s r : ZMod d)

def dial := gate A (fun i => s*i)
def onFirst := joined (dial A s) (0:Operator X)
def onSecond := joined (0:Operator X) (dial A (-s))

theorem dial_conserves {F : Operator X} (h : SymmetricOp F)
    (e : ZMod d → ℝ) (v : ∀ k, Eigen F (e k) (A.vec k)) :
    Commute (dial A s) F := conserved _ _ h e v

theorem dial_expand (c : ZMod d → ℂ) :
    dial A s (expand A.vec c) = expand A.vec (fun i => c i * phase false (s*i)) := by
  rw [dial,expand_eq,expand_eq,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,gate_vec,smul_smul]

theorem first_phase (b : X) :
    dial A s (fun a => (offsets A B).vec r (a,b)) =
      fun a => (offsets A B).vec (r+s) (a,b) := by
  have h (q : ZMod d) :
      (fun a => (offsets A B).vec q (a,b)) =
        expand A.vec (fun i => four q i * B.vec i b) := by
    funext a
    refine sum_congr rfl fun i _ => ?_
    change four q i * (A.vec i a * B.vec i b) = _
    ring
  rw [h,h,dial_expand]
  congr 1;funext i
  rw [four,four,add_mul,phase_add];ring

theorem second_phase (a : X) :
    dial B (-s) (fun b => (offsets A B).vec r (a,b)) =
      fun b => (offsets A B).vec (r-s) (a,b) := by
  have h (q : ZMod d) :
      (fun b => (offsets A B).vec q (a,b)) =
        expand B.vec (fun i => four q i * A.vec i a) := by
    funext b
    refine sum_congr rfl fun i _ => ?_
    change four q i * (A.vec i a * B.vec i b) = _
    ring
  rw [h,h,dial_expand]
  congr 1;funext i
  rw [four,four,sub_eq_add_neg,add_mul,phase_add];ring

theorem first_moves :
    onFirst A s ((offsets A B).vec r) = (offsets A B).vec (r+s) := by
  funext z
  change dial A s (fun a => (offsets A B).vec r (a,z.2)) z.1 + 0 = _
  rw [first_phase,add_zero]

theorem second_moves :
    onSecond B s ((offsets A B).vec r) = (offsets A B).vec (r-s) := by
  funext z
  change 0 + dial B (-s) (fun b => (offsets A B).vec r (z.1,b)) z.2 = _
  rw [second_phase,zero_add]

end ClockNetwork.Offset
