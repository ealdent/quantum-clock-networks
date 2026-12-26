import Formal.ClockInterveneSplit

/-! A private quarter-turn on each of two clocks. If the clocks are a
stationary subsystem, the two commands together do nothing to their
density matrix. This obstructs even a joint downstream procedure. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

abbrev Pair := Bool × Bool
abbrev Box := Pair × Pair

def charge (a : Bool) : ℝ := if a then 1 else 0
def energy := sumLaw charge charge
def whole := sumLaw energy energy

def turn (a i : Bool) : ℂ := if a && i then I else 1
def phase (a b : Bool) (i : Pair) := turn a i.1 * turn b i.2

theorem phase_unit (a b : Bool) (i : Pair) : phase a b i * conj (phase a b i) = 1 := by
  rcases i with ⟨i,j⟩
  cases a <;> cases b <;> cases i <;> cases j <;> simp [phase,turn]

theorem equal_phase (i j : Pair) (h : energy i = energy j) :
    phase true true i = phase true true j := by
  rcases i with ⟨x,y⟩
  rcases j with ⟨k,l⟩
  cases x <;> cases y <;> cases k <;> cases l <;>
    norm_num [energy,sumLaw,charge,phase,turn] at *

variable {Y : Type}

/-- Only the two sensors receive phases. No information-carrying
copy of the setting goes to the downstream response. -/
def set (a b : Bool) (ρ : Table (Pair × Y)) : Table (Pair × Y) :=
  fun i j => phase a b i.1 * conj (phase a b j.1) * ρ i j

theorem both_off (ρ : Table (Pair × Y)) : set false false ρ = ρ := by
  funext i j
  simp [set,phase,turn]

theorem set_state [Fintype Y] {ρ : Table (Pair × Y)} (h : State ρ) (a b : Bool) :
    State (set a b ρ) := by
  constructor
  · simpa only [total,set,phase_unit,one_mul] using h.one
  obtain ⟨D,inst,v,g⟩ := h.gram
  refine ⟨D,inst,fun i k => phase a b i.1 * v i k,?_⟩
  intro i j
  simp only [set,g i j,mul_sum,map_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem commute {E : Y → ℝ} {ρ : Table (Pair × Y)} (h : Invariant (sumLaw energy E) ρ)
    (a b : Bool) : Invariant (sumLaw energy E) (set a b ρ) := by
  intro i j e
  rw [set,h _ _ e,mul_zero]

theorem jointly_idle {s : Table Pair} (h : Invariant energy s) (r : Table Y) :
    set true true (tensor s r) = tensor s r := by
  funext i j
  by_cases e : energy i.1 = energy j.1
  · rw [set,equal_phase _ _ e,phase_unit,one_mul]
  simp [set,tensor,withProgram,h _ _ e]

theorem same_input [Fintype Y] {E : Y → ℝ} {ρ : Table (Pair × Y)}
    (h : Invariant (sumLaw energy E) ρ) (sep : Independent ρ) :
    set true true ρ = set false false ρ := by
  rw [both_off,← show separate ρ = ρ from sep]
  exact jointly_idle (left_fixed h) _

theorem common_reader [Fintype Y] {E : Y → ℝ} {ρ : Table (Pair × Y)}
    (h : Invariant (sumLaw energy E) ρ) (sep : Independent ρ)
    {R : Type} (response : Table (Pair × Y) → R) :
    response (set true true ρ) = response (set false false ρ) :=
  congrArg response (same_input h sep)

theorem crossed_reader [Fintype Y] {E : Y → ℝ} {ρ σ : Table (Pair × Y)}
    (h : Invariant (sumLaw energy E) ρ) {R : Type} (response : Table (Pair × Y) → R) :
    response (set true true (cross (tensor ρ σ))) =
      response (set false false (cross (tensor ρ σ))) := by
  rw [cross_product,both_off,jointly_idle (left_fixed h)]

def gap (ρ : Table (Pair × Y)) (response : Table (Pair × Y) → ℝ) :=
  response (set false false ρ) - response (set true true ρ)

/-- Compare the original rate with the one after replacing the
source-meter joint state by the product of its own marginals. -/
theorem needed_link [Fintype Y] {E : Y → ℝ} {ρ : Table (Pair × Y)}
    (h : Invariant (sumLaw energy E) ρ) (response : Table (Pair × Y) → ℝ)
    (ε : ℝ) (near : ∀ b, |response (set b b ρ) - response (set b b (separate ρ))| ≤ ε) :
    |gap ρ response| ≤ 2 * ε := by
  have x := near false
  have y := near true
  rw [both_off (separate ρ)] at x
  rw [show set true true (separate ρ) = separate ρ from jointly_idle (left_fixed h) _] at y
  unfold gap
  rw [abs_le] at x y ⊢
  constructor <;> linarith

end ClockNetwork.Intervene.PairTest
