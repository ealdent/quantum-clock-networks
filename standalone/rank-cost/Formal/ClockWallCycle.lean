import Formal.ClockSheets

/-!
Write motion on the blank configurations as the squared gradient along
the simultaneous step. This identity does not require a single orbit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

def delta (v : Index n q → ℂ) (r : Index n q) := v r - v (r-1)
def kinetic (v : Index n q → ℂ) := weight (delta v)
def backward (v : Index n q → ℂ) (r : Index n q) := v r - v (r+1)

omit [Fact (2 < n)] in
theorem reverse_energy (v : Index n q → ℂ) :
    weight (backward v) = kinetic v := by
  rw [kinetic,weight,weight,← Equiv.sum_comp (Equiv.addRight (1:Index n q))
    (fun r => Complex.normSq (delta v r))]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight,delta,backward,add_sub_cancel_right]
  rw [← neg_sub,Complex.normSq_neg]

omit [NeZero q] [NeZero n] in
theorem separated (r : Index n q) : r-1 ≠ r+1 := fun e => diff r.1 (congrArg Prod.fst e)

omit [NeZero q] in
theorem neighbors {r s : Index n q} (k : adjacent r s) : (graph n).Adj r.1 s.1 := by
  rcases k with l|l
  · exact Or.inl (congrArg Prod.fst l)
  exact Or.inr (congrArg Prod.fst l)

omit [NeZero q] in
theorem no_loop (r : Index n q) : ¬ adjacent r r := fun k =>
  (graph n).loopless r.1 (neighbors k)

theorem edge_motion (v : Index n q → ℂ) :
    (∑ i, ∑ j, Laplacian.edge adjacent v i j) / 2 = kinetic v := by
  have e (i j : Index n q) :
      Laplacian.edge adjacent v i j =
      (if j = i-1 then Complex.normSq (v i - v j) else 0) +
      (if j = i+1 then Complex.normSq (v i - v j) else 0) := by
    by_cases a : j = i-1
    · subst j; simp [Laplacian.edge,adjacent,separated i]
    simp [Laplacian.edge,adjacent,a]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  change (kinetic v + weight (backward v))/2 = _
  rw [reverse_energy]
  ring

end ClockNetwork.Wall
