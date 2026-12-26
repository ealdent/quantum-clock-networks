import Formal.ClockRelativeTime

/-!
The offset is an observable compatible with total energy.
The measurement acts jointly on both banks. It does not assign
an absolute time to either bank.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (s j : ZMod d)

def comparison (P : Pair G δ) (d : ℕ) [NeZero d] :=
  offsets (left P d) (right P d)

theorem comparison_energy :
    Eigen (independentOp (copies G (Slots d))) (total d δ)
      ((comparison P d).vec s) :=
  constant_energy _ _ _ (fun i => balanced_energy P i) (four s)

theorem comparison_unit : weight ((comparison P d).vec s) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,Family.orth,if_pos rfl,Complex.ofReal_one]

theorem comparison_reads :
    (comparison P d).detector.effect j ((comparison P d).vec s) ((comparison P d).vec s) =
    if s = j then 1 else 0 :=
  Family.reads_basis _ _ _

theorem comparison_invariant (h : SymmetricOp G) :
    Invariant (independentOp (copies G (Slots d))) (comparison P d).detector :=
  invariant_family (pair_sym _ (copies_sym _ h)) _ (fun _ => total d δ) (comparison_energy P)

theorem relative_clock (h : SymmetricOp G) :
    Invariant (independentOp (copies G (Slots d))) (comparison P d).detector ∧
    (∀ s, Eigen (independentOp (copies G (Slots d))) (total d δ) ((comparison P d).vec s)) ∧
    (∀ s j, (comparison P d).detector.effect j
      ((comparison P d).vec s) ((comparison P d).vec s) = if s = j then 1 else 0) ∧
    (∀ s t j, (readB P d).detector.outcome j
      ((readA P d).detector.post t (Function.curry ((comparison P d).vec s))) =
      if t-j = s then 1/(d:ℂ) else 0) :=
  ⟨comparison_invariant P h,comparison_energy P,comparison_reads P,
    offset_law (left P d) (right P d)⟩

end ClockNetwork.Register
