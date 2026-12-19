import Formal.ClockPointerReady
import Formal.ClockPointerOperator

/-!
Branch amplitudes on the actual memory basis. A missing report
has its own amplitude. Completed reports are the two spectral
projections of the local observable. No setting is divided out.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

section
variable (A : Test X) (r : Ket Bool) (u : Vector X)
def branch : Option Bool → Vector X
  | none => r.amp false • u
  | some true => r.amp true • yes A u
  | some false => r.amp true • no A u

theorem branch_of_mix (p : ℂ) (a : Option Bool) :
    mix A ((p*front r a) • u) ((p*front r (a.map Bool.not)) • u) =
    p • branch A r u a := by
  rcases a with _|b
  · rw [mix]
    change yes A _ + no A ((p * front r none) • u) = _
    rw [(branches A _).1]
    exact mul_smul ..
  cases b <;> funext x <;>
    simp [mix,front,branch,yes,no] <;> ring

theorem homogeneous (a : Option Bool) (p : ℂ) :
    branch A r (p • u) a = p • branch A r u a := by
  rcases a with _|b
  · exact smul_comm ..
  cases b <;> funext x <;> simp [branch,yes,no] <;> ring

end

variable (M : Experiment X) (p t r s : Ket Bool) (u : Vector X)
def memory := recorded M (initial p r) (initial t s) u

theorem first_stage (i : Label) (j : Bool) (b : Option Bool) :
    flank M.B (preparation (initial p r) (initial t s) u) i (j,b) =
      ((initial p r).amp i*t.amp j) • branch (M.B j) s u b := by
  change mix (M.B j) _ _ = _
  simp only [preparation,flip,calibrated,← mul_assoc]
  exact branch_of_mix ..

theorem reading (i j : Bool) (a b : Option Bool) :
    memory M p t r s u (i,a) (j,b) =
    (p.amp i*t.amp j) • branch (M.A i) r (branch (M.B j) s u b) a := by
  unfold memory recorded dress left reflect flank gate
  change mix (M.A i)
    (flank M.B (preparation (initial p r) (initial t s) u) (i,a) (j,b))
    (flank M.B (preparation (initial p r) (initial t s) u) (i,a.map Bool.not) (j,b)) = _
  rw [first_stage,first_stage,calibrated,calibrated,mul_right_comm (p.amp i),
    mul_right_comm (p.amp i) (front r (a.map Bool.not))]
  exact branch_of_mix ..

theorem commute_branch (i j : Bool) (a b : Option Bool) :
    branch (M.A i) r (branch (M.B j) s u b) a =
    branch (M.B j) s (branch (M.A i) r u a) b := by
  have m (T : Test X) (k : Ket Bool) (z : Vector X) (d : Option Bool) :
      branch T k z d = mix T (front k d • z) (front k (d.map Bool.not) • z) := by
    simpa using (branch_of_mix T k z 1 d).symm
  rw [m (M.A i),← homogeneous,← homogeneous]
  conv_rhs => rw [m (M.B j),← homogeneous,← homogeneous]
  rw [m (M.B j),m (M.B j),m (M.A i),m (M.A i),exchange _ _ (M.commute i j)]
  simp only [smul_smul,mul_comm]

end ClockNetwork.Notebook
