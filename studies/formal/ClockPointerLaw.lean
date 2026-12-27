import Formal.ClockPointerRead

/-!
Actual marginal probabilities in the memory basis. The setting
weights factor out before summing over the two reports. The
remaining response table is normalized and both marginals ignore
the remote setting. Blank answers are part of every sum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

abbrev Reply := Option Bool

theorem all_reports (A : Test X) (r : Ket Bool) (u : Vector X) :
    ∑ a, weight (branch A r u a) = weight u := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [branch,scaled,← mul_add,(conserved A u).1]
  rw [← add_mul,add_comm (Complex.normSq _),show Complex.normSq (r.amp true) +
    Complex.normSq (r.amp false) = 1 from choices r,one_mul]

variable (M : Experiment X) (p t r s : Ket Bool) (u : Vector X)
variable (i j : Bool) (a b : Reply)

def law := weight (branch (M.A i) r (branch (M.B j) s u b) a)
def seen (w : Joint X) := weight (w (i,a) (j,b))
def settings (w : Joint X) (i j : Bool) := ∑ a, ∑ b, weight (w (i,a) (j,b))

theorem response :
    seen i j a b (memory M p t r s u) = prob p i * prob t j * law M r s u i j a b := by
  rw [seen,reading,scaled,map_mul]
  rfl

theorem right_marginal : ∑ a, law M r s u i j a b = weight (branch (M.B j) s u b) :=
  all_reports ..

theorem left_marginal : ∑ b, law M r s u i j a b = weight (branch (M.A i) r u a) := by
  simp only [law,commute_branch M r s u i j]
  exact all_reports ..

theorem all : ∑ a, ∑ b, law M r s u i j a b = weight u := by
  simp only [left_marginal,all_reports]

theorem independent (w : weight u = 1) :
    settings (memory M p t r s u) i j = prob p i * prob t j := by
  change (∑ a, ∑ b, seen i j a b (memory M p t r s u)) = _
  simp only [response,← mul_sum,all,w,mul_one]

theorem clamped_law : seen i j a b (memory M (clamp i) (clamp j) r s u) =
    law M r s u i j a b := by rw [response,clamped,clamped,one_mul,one_mul]

theorem observing_vs_setting (w : weight u = 1) (h : prob p i ≠ 0) (k : prob t j ≠ 0) :
    seen i j a b (memory M p t r s u) / settings (memory M p t r s u) i j =
      seen i j a b (memory M (clamp i) (clamp j) r s u) := by
  rw [response,independent M p t r s u i j w,clamped_law]
  field_simp

end ClockNetwork.Notebook
