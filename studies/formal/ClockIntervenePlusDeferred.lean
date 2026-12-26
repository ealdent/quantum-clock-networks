import Formal.ClockIntervenePlusCircuit
import Formal.ClockIntervenePlusFit

/-! Both checks can be recorded coherently. Measure flags, choices and answers together at the end. Failed trials are counted as one explicit outcome. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
variable [Fintype O] [Fintype A]
variable (T : Detector A O) (H K : A → ℝ) (t : ℝ)

def raw (R : Table (Question m × A)) :=
  (report (report T m) 2).output (lateState H K t R)

def countAll (p : Question 2 × O → ℝ) : Option O → ℝ
  | none => ∑ v ∈ univ.erase ok, ∑ o, p (v,o)
  | some o => p (ok,o)

theorem total_count {p : Question 2 × O → ℝ} (s : Prob p) :
    ∑ i, countAll p i = 1 := by
  rw [Fintype.sum_option]
  simp only [countAll]
  rw [add_comm,add_sum_erase _ (fun v => ∑ o, p (v,o)) (mem_univ ok)]
  have a := s.total
  rwa [Fintype.sum_prod_type] at a

theorem pass_branch (R : Table (Question m × A)) (z : Question m × O) :
    raw T H K t R (ok,z) = result T H K t R (some z) := by
  rw [raw,reads,green]
  rfl

/-- Equality of the full scored laws, with completely arbitrary
initial correlations, including at zero success probability. -/
theorem deferred [NeZero m] {R : Table (Question m × A)} (s : State R) :
    countAll (raw T H K t R) = result T H K t R := by
  have n : Prob (raw T H K t R) := (report (report T m) 2).valid (late_valid s H K t)
  have e := (total_count n).trans (valid_result T H K t s).total.symm
  rw [Fintype.sum_option,Fintype.sum_option] at e
  have g (z : Question m × O) :
      countAll (raw T H K t R) (some z) = result T H K t R (some z) :=
    pass_branch T H K t R z
  funext y
  cases y with
  | some z => exact g z
  | none =>
    simp only [g] at e
    exact add_right_cancel e

omit [Fintype A] in
theorem fixed_readout {L : A → ℝ} (h : Bridge.conserving L T) (m : ℕ) :
    Bridge.conserving (fun x => L x.2.2) (report (report T m) 2) :=
  fun v => commutes _ (fun _ => commutes T h _) v
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
