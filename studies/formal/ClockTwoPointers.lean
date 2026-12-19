import Formal.ClockPointer

/-!
Either observer may write first. On any wave of the two memories
the joint change of basis is the same, preserves the total mass
and undoes itself. This includes entangled pointer inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

theorem exchange (A B : Test X) (k : Together A B) (r s u v : Vector X) :
    mix A (mix B r s) (mix B u v) = mix B (mix A r u) (mix A s v) := by
  funext x
  simp only [mix,split_yes,split_no,map_smul,map_add,map_sub,k _,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def reflect (w : Joint X) : Joint X := fun i j => w j i
def flank (F : Settings X) (w : Joint X) : Joint X := fun i => gate F (w i)
def left (F : Settings X) (w : Joint X) := reflect (flank F (reflect w))
def total (w : Joint X) := ∑ i, ∑ j, weight (w i j)

variable (F : Settings X) (w : Joint X)

omit [Fintype X] in
theorem reflect_twice : reflect (reflect w) = w := rfl
theorem twice : flank F (flank F w) = w := funext fun i => reversible F (w i)
theorem left_twice : left F (left F w) = w := by
  rw [left,left,reflect_twice,twice,reflect_twice]

theorem reflection : total (reflect w) = total w := sum_comm
theorem mass : total (flank F w) = total w :=
  sum_congr rfl fun _ _ => isometry _ _

theorem left_mass : total (left F w) = total w := by
  rw [left,reflection,mass,reflection]

variable (M : Experiment X)

def dress (w : Joint X) := left M.A (flank M.B w)

theorem commute : dress M w = flank M.B (left M.A w) := by
  funext i j
  exact exchange _ _ (M.commute i.1 j.1) (w i j) (w i (flip j))
    (w (flip i) j) (w (flip i) (flip j))

theorem recover : dress M (dress M w) = w := by
  rw [commute w M,dress,twice,left_twice]

theorem unitary : total (dress M w) = total w := by rw [dress,left_mass,mass]

theorem joint_linear (u : Joint X) (a b : ℂ) :
    dress M (fun i j => a • w i j - b • u i j) =
    fun i j => a • dress M w i j - b • dress M u i j := by
  have l (F : Settings X) (r s : Joint X) :
      flank F (fun i j => a • r i j - b • s i j) =
      fun i j => a • flank F r i j - b • flank F s i j :=
    funext fun i => linear F _ _ _ _
  unfold dress left
  rw [l]
  exact congrArg reflect (l M.A (reflect (flank M.B w)) (reflect (flank M.B u)))

end ClockNetwork.Notebook
