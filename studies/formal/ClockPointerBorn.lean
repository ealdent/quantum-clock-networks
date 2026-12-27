import Formal.ClockPointerLaw

/-!
Resolving the status of each memory yields the corresponding
projected joint state. Completion probability factors for every
setting pair, independently of the state being measured.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

def project (A : Test X) (a : Bool) (u : Vector X) := if a then yes A u else no A u

theorem two_branches (A : Test X) (u : Vector X) :
    weight (project A true u) + weight (project A false u) = weight u :=
  (conserved A u).1

theorem complete (A : Test X) (r : Ket Bool) (u : Vector X) (a : Bool) :
    branch A r u (some a) = r.amp true • project A a u := by cases a <;> rfl

theorem fixed_sign (A : Test X) (a : Bool) (u : Vector X) (c : ℂ) :
    project A a (c • u) = c • project A a u := by
  cases a <;> funext x <;> simp [project,yes,no] <;> ring

variable (M : Experiment X) (r s : Ket Bool) (u : Vector X) (i j a b : Bool)
def full := weight (project (M.A i) a (project (M.B j) b u))

theorem full_report :
    law M r s u i j (some a) (some b) = prob r true * prob s true * full M u i j a b := by
  rw [law,complete,complete,fixed_sign,scaled,scaled,← mul_assoc]
  rfl

theorem blank_report : law M r s u i j none none = prob r false * prob s false * weight u := by
  rw [law,branch,branch,scaled,scaled,← mul_assoc]
  rfl

theorem first_report : law M r s u i j (some a) none =
    prob r true * prob s false * weight (project (M.A i) a u) := by
  rw [law,branch,complete,fixed_sign,scaled,scaled,← mul_assoc]
  rfl

theorem second_report : law M r s u i j none (some b) =
    prob r false * prob s true * weight (project (M.B j) b u) := by
  rw [law,complete,branch,scaled,scaled,← mul_assoc]
  rfl

theorem reverse_full : full M u i j a b = weight (project (M.B j) b (project (M.A i) a u)) := by
  have h := commute_branch M (clamp true) (clamp true) u i j (some a) (some b)
  simp only [complete,clamp,if_true,one_smul] at h
  exact congrArg weight h

theorem first_total :
    full M u i j a true + full M u i j a false = weight (project (M.A i) a u) := by
  rw [reverse_full,reverse_full,two_branches]

theorem second_total :
    full M u i j true b + full M u i j false b = weight (project (M.B j) b u) :=
  two_branches ..

theorem both (h : weight u = 1) :
    ∑ a, ∑ b, law M r s u i j (some a) (some b) = prob r true * prob s true := by
  simp only [full_report,← mul_sum,Fintype.sum_bool,first_total,two_branches,h,mul_one]

theorem difference_full :
    (full M u i j true true + full M u i j false false) -
    (full M u i j true false + full M u i j false true) = Bell.corr M u i j :=
  Bell.born ..

end ClockNetwork.Notebook
