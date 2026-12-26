import Formal.ClockInterveneTransport

/-! The grid control on the whole clock batch is the tensor product of the same twist on each copy. Meter inputs are independently prepared. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {I O U : Type}

theorem wave_sum (f : I → ℝ) (s : Finset I) :
    Pulse.wave (∑ i ∈ s, f i) = ∏ i ∈ s, Pulse.wave (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Pulse.wave]
  | @insert i u h p => rw [sum_insert h,prod_insert h,Pulse.wave_add,p]

variable (P Q : A → ℝ) (t : ℝ) [Fintype I]

theorem commands (q : Question m) (x : I → A) :
    Pulse.wave (phase (energySum I P) (energySum I Q) t q x) =
      ∏ i, Pulse.wave (phase P Q t q (x i)) := by
  simp only [phase,energySum,mul_sum,← sum_add_distrib,wave_sum]

theorem factorized (ρ : Table A) (τ : Table B) (q : Question m) :
    port (regroup I A B).symm (bench (energySum I P) (energySum I Q) t
      (series I ρ) (series I τ) q) = series I (bench P Q t ρ τ q) := by
  funext x y
  simp only [port,series,bench,tensor,withProgram,stack,drive,Pulse.kick,
    Function.comp_apply,commands,map_prod,prod_mul_distrib]
  rfl

variable [Fintype A] [Fintype B] [DecidableEq I] [Fintype O] [Fintype U]

def run (T : I → Detector (A × B) O) (o : U ≃ (I → O)) :=
  relabel (regroup I A B) o (parallel T)

omit [Fintype A] [Fintype B] in
theorem run_fixed {F : B → ℝ} {T : I → Detector (A × B) O}
    (o : U ≃ (I → O)) (p : ∀ i, conserving (sumLaw (P + Q) F) (T i)) :
    conserving (sumLaw (energySum I P + energySum I Q) (energySum I F)) (run T o) :=
  relabel_fixed _ o (parallel_fixed p) (sum_rule P Q F)

theorem probabilities {ρ : Table A} {τ : Table B} (s : State ρ) (a : State τ)
    (q : Question m) (T : I → Detector (A × B) O) (o : U ≃ (I → O)) (v : U) :
    (run T o).output (bench (energySum I P) (energySum I Q) t (series I ρ) (series I τ) q) v =
      ∏ i, (T i).output (bench P Q t ρ τ q) (o v i) := by
  rw [run,relabel_read,factorized]
  exact independent T (ρ := fun _ => bench P Q t ρ τ q)
    (fun _ => tensor_state (valid_drive s P Q t q) a) _
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
