import Formal.ClockInterveneSeedLocal

/-! Sharp converse to the rank test. An equally weighted grid of common time shifts gives exactly the stationary state required for all conserving records on the same clock and meter registers. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
open Pattern
def energyPair (m : ℕ) : Four (Fin m) → ℝ := sumLaw (P + Q : Port m → ℝ) F
def clockMeter (x : Four (Fin m)) : Question m := (x.1.1,x.2.1)
def label (x : Four (Fin m)) := difference (clockMeter x)
def time (m : ℕ) (i : Fin (span m)) := i.val * step m

theorem nonzero {x y : Four (Fin m)} (h : freshSource _ x y ≠ 0) :
    Correlation.repeated x ∧ Correlation.repeated y := by
  by_contra t
  apply h
  unfold Correlation.repeated at t
  simp only [freshSource,tensor,withProgram,outer,wavePair]
  split_ifs <;> simp_all

theorem energy_level {x : Four (Fin m)} (a : Correlation.repeated x) :
    energyPair m x = 2*((label x).val - ((m-1:ℕ):ℝ)) := by
  have t : x.2.1.val ≤ m-1 := by omega
  simp only [energyPair,sumLaw,F,Pi.neg_apply,Pi.add_apply,P,Q,label,difference,clockMeter,
    ← a.1,← a.2,Nat.cast_add,Nat.cast_sub t]
  ring

theorem distinct {x y : Four (Fin m)} (a : Correlation.repeated x)
    (b : Correlation.repeated y) (e : energyPair m x ≠ energyPair m y) :
    label x ≠ label y := by
  intro h
  apply e
  rw [energy_level a,energy_level b,h]

theorem phase_eq (i : Fin (span m)) {x y : Four (Fin m)} (a : Correlation.repeated x)
    (b : Correlation.repeated y) :
    Pulse.wave (time m i * (energyPair m x - energyPair m y)) =
      Ladder.χ (label x) i * conj (Ladder.χ (label y) i) := by
  rw [energy_level a,energy_level b,Ladder.χ,Ladder.χ,Ladder.mode,Ladder.mode,
    ← raised,← raised,ratio]
  unfold time step span
  congr 1
  ring

variable [NeZero m]
def replacement (m : ℕ) := cut (energyPair m) (freshSource (Fin m))

theorem enough :
    mixture (replacement m) (equal (Fin (span m)))
      (fun i => turn (P+Q) (target m) (time m i))
      (fun i => turn F (target m) (time m i)) := by
  apply realize _ _ pair_valid pair_valid
  intro x y h e
  obtain ⟨a,b⟩ := nonzero (x := x) (y := y) h
  change ∑ i, Pulse.wave (time m i * (energyPair m x - energyPair m y)) = 0
  simp only [fun i => phase_eq i a b,Ladder.orthogonality]
  simp [diagOne,distinct a b e]

theorem same_hardware :
    State (replacement m) ∧ Invariant (energyPair m) (replacement m) ∧
    costAtMost (replacement m) (span m) ∧
    sameRecords (energyPair m) (replacement m) (freshSource (Fin m)) :=
  ⟨cut_state _ fresh_valid.1,Sector.fixed _ _,⟨_,_,_,_,_,(Fintype.card_fin _).le,enough⟩,
    records _ _⟩
end Seed
end Decision

end ClockNetwork.Intervene.Visibility
