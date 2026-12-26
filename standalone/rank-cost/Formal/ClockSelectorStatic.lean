import Formal.ClockSelectorWiring

/-!
The parent in the original two-bank space. It is a positive,
conserved observable with exactly one minimizing ray, the state
whose two clocks were already proved to synchronize.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (u : Sides m X → ℂ)

def charge := (dot u (parent P m u)).re
theorem charge_eq : charge P u = loss (cell P) (wire m X u) := by
  rw [charge,← wire_dot u,parent_wire,expectation,Complex.ofReal_re]

theorem charge_nonneg : 0 ≤ charge P u := by rw [charge_eq]; exact positive ..

theorem unique : charge P u = 0 ↔ ∃ c : ℂ, u = c • prepared P (m+1) := by
  rw [charge_eq,ground_iff,same_clock]
  exact exists_congr fun c => by rw [← map_smul,(wire m X).injective.eq_iff]

theorem unique_kernel : parent P m u = 0 ↔ ∃ c : ℂ, u = c • prepared P (m+1) := by
  rw [← (wire m X).map_eq_zero_iff,parent_wire,kernel_iff,same_clock]
  exact exists_congr fun c => by rw [← map_smul,(wire m X).injective.eq_iff]

theorem selection (s : SymmetricOp G) (m : ℕ) :
    SymmetricOp (parent P m) ∧
    Commute (parent P m) (freeEnergy G m) ∧
    (∀ v, 0 ≤ charge P (m:=m) v) ∧
    (∀ v, parent P m v = 0 ↔ ∃ c : ℂ, v = c • prepared P (m+1)) ∧
    weight (prepared P (m+1)) = 1 ∧
    Eigen (freeEnergy G m) (total (m+1) δ) (prepared P (m+1)) :=
  ⟨parent_sym P m,parent_conserves P s m,charge_nonneg P,unique_kernel P,
    shared_unit _ _,sharp P⟩

end ClockNetwork.Selection
