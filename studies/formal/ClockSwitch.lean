import Formal.ClockDial

/-!
Actual setting changes at the two laboratories. Undo only the
local pointer, rotate its choice, and reapply that pointer. On all
inputs these two operations commute and preserve mass. On any
steady input with fair settings they realize deterministic choices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

variable (k l : Bool) (w : Joint X)
def turnRight := reflect (turn l (reflect w))

omit [Fintype X] in
theorem independent_dials : turn k (turnRight l w) = turnRight l (turn k w) := by
  funext i j x
  simp only [turnRight,turn,reflect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype X] in
theorem swapped (L R : Ket Label) (u : Vector X) :
    reflect (preparation L R u) = preparation R L u := by
  funext i j; simp [preparation,reflect,mul_comm]

omit [Fintype X] in
theorem turn_second (L : Ket Label) (s : Ket Bool) (u : Vector X) :
    turnRight l (preparation L (initial fair s) u) = preparation L (initial (clamp l) s) u := by
  rw [turnRight,swapped,turn_prepared,swapped]

variable (F : Settings X) (M : Experiment X)

def setFirst := left F (turn k (left F w))
def setSecond := flank F (turnRight l (flank F w))

theorem back_first : setFirst k (setFirst k w F) F = w := by
  rw [setFirst,setFirst,left_twice,turn_twice,left_twice]

theorem back_second : setSecond l (setSecond l w F) F = w := by
  rw [setSecond,setSecond,twice,turnRight,turnRight,reflect_twice,turn_twice,reflect_twice,twice]

theorem mass_first : total (setFirst k w F) = total w := by
  rw [setFirst,left_mass,turn_mass,left_mass]

theorem mass_second : total (setSecond l w F) = total w := by
  rw [setSecond,mass,turnRight,reflection,turn_mass,reflection,mass]

theorem dial_first : setFirst k (dress M w) M.A = dress M (turn k w) := by
  rw [setFirst,dress,dress,left_twice,remote_turn]

theorem dial_second : setSecond l (dress M w) M.B = dress M (turnRight l w) := by
  rw [setSecond,commute,twice,commute,left,left,turnRight,reflect_twice,remote_turn,
    turnRight,reflect_twice]

theorem local_commute :
    setFirst k (setSecond l w M.B) M.A = setSecond l (setFirst k w M.A) M.B := by
  have h (z : Joint X) : setFirst k (setSecond l (dress M z) M.B) M.A =
      setSecond l (setFirst k (dress M z) M.A) M.B := by
    rw [dial_second,dial_first,dial_first,dial_second,independent_dials]
  simpa only [recover] using h (dress M w)

variable (p t r s : Ket Bool) (u : Vector X)

theorem first_write : setFirst k (memory M fair t r s u) M.A = memory M (clamp k) t r s u := by
  rw [memory,memory,recorded,recorded,dial_first,turn_prepared]

theorem second_write : setSecond l (memory M p fair r s u) M.B = memory M p (clamp l) r s u := by
  rw [memory,memory,recorded,recorded,dial_second,turn_second]

end ClockNetwork.Notebook
