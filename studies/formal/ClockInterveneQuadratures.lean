import Formal.ClockInterveneHidden

/-! The four agreement rates determine two complex coherences, without
assuming that either single bit is fair. With fair bits they determine
the entire answer table. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

abbrev Profile := Bool → Bool → ℝ

def rates (ρ : Table Box) (a b : Bool) := rate (set a b ρ)

def sumPart (p : Profile) : ℂ :=
  ⟨(p false false - p true true)/2,(p true false + p false true - 1)/2⟩
def diffPart (p : Profile) : ℂ :=
  ⟨(p false false + p true true - 1)/2,(p true false - p false true)/2⟩

def prediction (z w : ℂ) : Profile
  | false,false => 1/2 + z.re + w.re
  | false,true => 1/2 + z.im - w.im
  | true,false => 1/2 + z.im + w.im
  | true,true => 1/2 - z.re + w.re

theorem four_rates {ρ : Table Box} (s : State ρ) :
    rates ρ = prediction (signal ρ low) (signal ρ up) := by
  funext a b
  rw [rates,rate_formula (set_state s a b),four_terms,
    show signal ρ high = conj (signal ρ low) from conjugate_signal s low,
    show signal ρ down = conj (signal ρ up) from conjugate_signal s up]
  cases a <;> cases b <;> simp [prediction,turn,mul_re] <;> ring

theorem decode (z w : ℂ) :
    sumPart (prediction z w) = z ∧ diffPart (prediction z w) = w := by
  constructor <;> apply Complex.ext <;> simp [sumPart,diffPart,prediction] <;> ring

theorem encode (p : Profile) : prediction (sumPart p) (diffPart p) = p := by
  funext a b
  cases a <;> cases b <;> simp [prediction,sumPart,diffPart] <;> ring

theorem read_both {ρ : Table Box} (s : State ρ) :
    sumPart (rates ρ) = signal ρ low ∧ diffPart (rates ρ) = signal ρ up := by
  rw [four_rates s]
  exact decode _ _

abbrev Data := Bool → Bool → Bool → Bool → ℝ
def records (ρ : Table Box) (a b r t : Bool) := (count ρ a b r t).re
def observed (p : Data) (a b : Bool) := p a b false false + p a b true true
def fairTable (p : Profile) (a b r t : Bool) :=
  if r = t then p a b / 2 else (1-p a b)/2

theorem measured (ρ : Table Box) : observed (records ρ) = rates ρ := by
  funext a b
  exact (rate_counts ρ a b).symm

theorem balanced_table {ρ : Table Box} (h : State ρ) (g : Balanced ρ) :
    records ρ = fairTable (rates ρ) := by
  funext a b r t
  rw [records,count_formula h g,fairTable,rates,rate_formula (set_state h a b)]
  cases r <;> cases t <;> simp [sgn,div_ofNat_re] <;> ring

end ClockNetwork.Intervene.PairTest
