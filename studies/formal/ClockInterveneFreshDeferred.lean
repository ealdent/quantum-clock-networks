import Formal.ClockInterveneFreshOutcome

/-! Keep both local memory readings as well as every setting and detector output. A single readout after the gate gives the same law as reading the memories immediately. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
variable [Fintype A] [Fintype O] (T : Detector A O) (H K : A → ℝ) (t : ℝ)

def thenTurn (S : Table (Question m × Question m × A)) :=
  Pulse.kick (fun z => gate H K t z.2) S

def record (S : Table (Question m × Question m × A)) :=
  (report (report T m) m).output (thenTurn H K t S)

theorem early (S : Table (Question m × Question m × A)) (k : Question m)
    (z : Question m × O) :
    record T H K t S (k,z) = trial T H K t (block S k) z := by
  rw [record,reads]
  rfl

theorem record_valid {S : Table (Question m × Question m × A)} (a : State S) :
    Prob (record T H K t S) :=
  (report (report T m) m).valid (Pulse.valid (fun _ => Pulse.wave_unit _) a)

omit [Fintype A] in
theorem allowed (m : ℕ) {L : A → ℝ} (e : Bridge.conserving L T) :
    Bridge.conserving (fun x => L x.2.2) (report (report T m) m) :=
  fun v => commutes _ (fun _ => commutes T e _) v

variable [NeZero m]

theorem deferred (b : Question m) (R : Table (Question m × A))
    (k q : Question m) (o : O) :
    record T H K t (written b R) (k,q,o) =
      portion m * T.output (drive H K t q (right (part b R k))) o := by
  rw [early]
  exact Internal.law T H K t (per_outcome b R k) q o

theorem retained (b : Question m) (R : Table (Question m × A)) (z : Question m × O) :
    ∑ k, record T H K t (written b R) (k,z) = play T H K t R z := by
  simp only [early,play,← forget b R]
  let D := report T m
  change ∑ k, D.output (applyGate H K t (part b R k)) z =
    D.output (applyGate H K t (∑ k, part b R k)) z
  simp only [Detector.output,weight,applyGate,Pulse.kick,sum_apply,mul_sum,sum_mul,
    ← Complex.re_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

theorem all_still (L : A → ℝ) {R : Table (Question m × A)} (a : State R) :
    ∃ S, State S ∧ Invariant (ignoreLabel L) S ∧
    ∀ (b : Question m) (H K : A → ℝ) (t : ℝ) (O : Type) (_ : Fintype O)
      (T : Detector A O), Bridge.conserving L T →
      record T H K t (written b S) = record T H K t (written b R) := by
  refine ⟨cut (ignoreLabel L) R,cut_state _ a,Sector.fixed _ _,?_⟩
  intro b H K t O _ T s
  let L' := fun x : Question m × Question m × A => L x.2.2
  have e : thenTurn H K t (written b (cut (ignoreLabel L) R)) =
      cut L' (thenTurn H K t (written b R)) := by
    funext ⟨k,q,x⟩ ⟨l,w,y⟩
    by_cases h : L x = L y <;>
      simp [thenTurn,Pulse.kick,written,attached_entry,cut,L',ignoreLabel,h]
  funext v
  rw [record,e,record,Detector.output,Detector.output,invariant_read (allowed T _ s v)]
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
