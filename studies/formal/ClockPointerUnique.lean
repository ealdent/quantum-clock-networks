import Formal.ClockPointerStats

/-!
For binary measurements the two single-site means and product
mean determine the entire table. This remains true when either
pointer may be blank, with the completion factors fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

variable (A : Test X) (u v : Vector X)

theorem one_law (w : weight u = weight v) (h : Bell.avg A u = Bell.avg A v) (a : Bool) :
    weight (project A a u) = weight (project A a v) := by
  cases a
  · change weight (no A u) = weight (no A v)
    linarith only [minus A u,minus A v,w,h]
  change weight (yes A u) = weight (yes A v)
  linarith only [Bell.plus A u,Bell.plus A v,w,h]

variable (M : Experiment X) (r s : Ket Bool) (i j : Bool)
variable (w : weight u = weight v)
variable (h : Bell.avg (M.A i) u = Bell.avg (M.A i) v)
variable (k : Bell.avg (M.B j) u = Bell.avg (M.B j) v)
variable (t : Bell.corr M u i j = Bell.corr M v i j)
include w h k t

theorem same_full (a b : Bool) : full M u i j a b = full M v i j a b := by
  have p (l) : full M u i j l true + full M u i j l false =
      full M v i j l true + full M v i j l false := by
    rw [first_total,first_total,one_law _ u v w h]
  have q (l) : full M u i j true l + full M u i j false l =
      full M v i j true l + full M v i j false l := by
    rw [second_total,second_total,one_law _ u v w k]
  cases a <;> cases b <;>
    linarith only [p true,p false,q true,t,difference_full M u i j,difference_full M v i j]

theorem same_law (a b : Reply) :
    law M r s u i j a b = law M r s v i j a b := by
  rcases a with _|x <;> rcases b with _|y
  · rw [blank_report,blank_report,w]
  · rw [second_report,second_report,one_law _ u v w k]
  · rw [first_report,first_report,one_law _ u v w h]
  rw [full_report,full_report,same_full u v M i j w h k t]

end ClockNetwork.Notebook
