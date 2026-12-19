import Formal.ClockMonitorSelector

/-!
All eight rules other than comparison intertwine the
diagonal reading exactly. In the comparison term the
diagonal parts cancel and a difference of two cross
terms remains.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
variable (f : Bool → ZMod d → ℝ) (b : ℝ) (k : close f b)
variable (A B : Family (ZMod d) X)
def flagOf : Rule → Bool
  | .early | .missingA | .missingB => true
  | _ => false
def checkRow (p : Choice d) (u : Space d X → ℂ) (i : Rule) :=
  Offset.residual A B p (row u p) i

variable (p : Choice d) (u v : Space d X → ℂ)
theorem other (i : Rule) (e : i ≠ .compare) :
    checkRow A B p (applyFace f X u) i =
      face f (flagOf i) X (checkRow A B p u i) := by
  cases i
  · exact (start_row f A B _).symm
  all_goals first | exact (e rfl).elim | rfl |
    (simp [checkRow,Offset.residual,row_action,flagOf,first,second,onlyA,onlyB,
      Offset.start,both,map_sub,carrier])

def delta (i : Rule) :=
  dot (checkRow A B p (applyFace f X u) i) (checkRow A B p v i) -
  dot (checkRow A B p u i) (checkRow A B p (applyFace f X v) i)

theorem keep : ∑ i, delta f A B p u v i = delta f A B p u v .compare := by
  rw [sum_eq_single Rule.compare]
  · intro i _ e
    rw [delta,other f A B p u i e,other f A B p v i e,face_sym,sub_self]
  simp

theorem across (x y z w : Device d X → ℂ) :
    let W := Offset.write (offsets A B)
    dot (face f true X x - W (face f false X y)) (z-W w) -
    dot (x-W y) (face f true X z - W (face f false X w)) =
    dot (jump f A B y) z - dot x (jump f A B w) := by
  dsimp only
  simp only [jump,map_sub,dot_sub_l,dot_sub_r,(write_unitary _).1,face_sym f _ _ _]
  ring

theorem exact_change : delta f A B p u v .compare =
    dot (jump f A B (row u p both)) (row v p stored) -
    dot (row u p stored) (jump f A B (row v p both)) :=
  across f A B (row u p stored) (row u p both) (row v p stored) (row v p both)

end ClockNetwork.Monitor
