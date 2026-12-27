import Formal.ClockIntervenePrivateCoins

/-! One fixed diagonal gate replaces both variable commands. On split inputs it factors into two local controls. It commutes with every diagonal energy law. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
variable (H K : A → ℝ) (t : ℝ)

def gate (x : Question m × A) := Pulse.wave (phase H K t x.1 x.2)

def applyGate (R : Table (Question m × A)) := Pulse.kick (gate H K t) R

def localTurn (t : ℝ) (q : Fin m) (e : ℝ) := Pulse.wave (t*q.val*e)

theorem factors (q : Question m) (x : A) :
    gate H K t (q,x) = localTurn t q.1 (H x) * localTurn t q.2 (K x) := by
  rw [localTurn,localTurn,← Pulse.wave_add,gate,phase]
  congr 1
  ring

theorem local_control (h : A → ℝ) (k : B → ℝ) (q : Question m) (a : A) (b : B) :
    gate (fun x : A × B => h x.1) (fun x => k x.2) t (q,a,b) =
    localTurn t q.1 (h a) * localTurn t q.2 (k b) :=
  factors _ _ _ q _

theorem unit_modulus (x : Question m × A) :
    gate H K t x * conj (gate H K t x) = 1 := Pulse.wave_unit _

theorem valid [Fintype A] {R : Table (Question m × A)} (s : State R) :
    State (applyGate H K t R) := Pulse.valid (unit_modulus H K t) s

theorem undo (R : Table (Question m × A)) :
    Pulse.kick (fun x => conj (gate H K t x)) (applyGate H K t R) = R :=
  Pulse.reversible (unit_modulus H K t) R

theorem conserved {L : Question m × A → ℝ} {R : Table (Question m × A)}
    (s : Invariant L R) : Invariant L (applyGate H K t R) := by
  intro x y h
  rw [applyGate,Pulse.kick,s x y h,mul_zero]

theorem branch (R : Table (Question m × A)) (q : Question m) :
    block (applyGate H K t R) q = drive H K t q (block R q) := rfl

theorem driven_block {R : Table (Question m × A)} {ρ : Table A} (s : Fresh R ρ)
    (q : Question m) (i j : A) :
    block (applyGate H K t R) q i j =
      (portion m : ℂ) * drive H K t q ρ i j := by
  simp only [branch,drive,Pulse.kick]
  rw [s q i j]
  ring

theorem indistinguishable [NeZero m] {R : Table (Question m × A)}
    {ρ : Table A} (s : Fresh R ρ)
    (h : Invariant (ignoreLabel (fun x => H x + K x)) R)
    {q w : Question m} (e : difference q = difference w) :
    block (applyGate H K t R) q = block (applyGate H K t R) w := by
  funext i j
  rw [driven_block H K t s,driven_block H K t s,blind H K t e (source_fixed s h)]
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
