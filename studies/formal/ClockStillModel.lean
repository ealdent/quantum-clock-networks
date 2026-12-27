import Formal.ClockStillGround
import Mathlib.Tactic.DeriveFintype

/-! Nine undated qubits. The Hamiltonian is specified by the enabled
neighbourhood rules. The global Boolean polynomial certifies consistency. -/
noncomputable section
namespace ClockNetwork.StillModel
open StillGround

inductive Site where
  | D | B | X₁ | X₂ | A₁ | A₂ | Q | K | W
  deriving DecidableEq, Fintype
open Site

abbrev Bits := Cube Site
abbrev Vector := Ket Site

def enabled : Site → Bits → Bool
  | D, x => !(x A₁ || x A₂ || x W)
  | _, _ => true

def rule (i : Site) (x : Bits) : Bool :=
  match i with
  | D => x B
  | B => x D
  | X₁ => !x D && x A₂
  | X₂ => x D && x A₁
  | A₁ => x D && x X₂
  | A₂ => !x D && x X₁
  | Q => x D && x K && x W
  | K => x D && !x Q && x W
  | W => x D && x K && !x Q

def contacts : Site → Finset Site
  | D => {D,B,A₁,A₂,W}
  | B => {D,B}
  | X₁ | A₂ => {D,X₁,A₂}
  | X₂ | A₁ => {D,X₂,A₁}
  | Q | K | W => {D,Q,K,W}

theorem size (i : Site) : i ∈ contacts i ∧ (contacts i).card ≤ 5 := by
  cases i <;> decide

theorem neighbourhood (i : Site) (x y : Bits) (eq : ∀ j ∈ contacts i, x j = y j) :
    enabled i x = enabled i y ∧ rule i x = rule i y := by
  cases i <;> simp [contacts] at eq <;> simp [enabled, rule, eq]

def polynomial (x : Bits) : Bool :=
  (x D && x B) ^^ (x D && x X₂ && x A₁) ^^ (!x D && x X₁ && x A₂) ^^
    (x D && x K && !x Q && x W)

private theorem cancel (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Taking a Boolean difference never requires a gate for the polynomial. -/
theorem difference (i : Site) (x : Bits) (on : enabled i x = true) :
    (polynomial x ^^ polynomial (StillGround.flip i x)) = rule i x := by
  unfold polynomial
  rw [cancel, cancel (_ ^^ _ ) _ (_ ^^ _) _, cancel (_ && _) (_ && _) (_ && _) (_ && _)]
  cases i <;> simp [StillGround.flip, rule, enabled] at *
  · obtain ⟨⟨h₁,h₂⟩,h₃⟩ := on
    simp [h₁,h₂,h₃]
    cases x D <;> cases x B <;> rfl
  · cases x D <;> cases x B <;> rfl
  · cases x D <;> cases x X₁ <;> cases x A₂ <;> rfl
  · cases x D <;> cases x X₂ <;> cases x A₁ <;> rfl
  · cases x D <;> cases x X₂ <;> cases x A₁ <;> rfl
  · cases x D <;> cases x X₁ <;> cases x A₂ <;> rfl
  all_goals cases x D <;> cases x K <;> cases x Q <;> cases x W <;> rfl

def term (i : Site) (f : Vector) (x : Bits) :=
  if enabled i x then (f x - sign (rule i x) * f (StillGround.flip i x))/2 else 0

theorem physical (i : Site) (f : Vector) : term i f = P polynomial enabled i f := by
  funext x
  by_cases e : enabled i x = true
  · simp only [term, e, if_true, P, G, S, phase, ← sign_xor, difference i x e]
  · simp [term, P, G, e]

theorem stable : Stable enabled := by
  intro i x
  cases i <;> rfl

theorem connected : Connected enabled := by
  apply connected_base enabled D rfl
  intro j hj x
  cases j <;> first | rfl | contradiction

theorem unique (f : Vector) :
    (∀ i, term i f = 0) ↔ ∃ c : ℂ, ∀ x, f x = c * sign (polynomial x) := by
  simp_rw [physical]
  exact ground_iff polynomial enabled f connected

theorem zero_energy (f : Vector) :
    energy polynomial enabled f = 0 ↔ ∃ c : ℂ, ∀ x, f x = c * sign (polynomial x) :=
  energy_zero_iff polynomial enabled f stable connected

theorem count : Fintype.card Bits = 512 := by
  rw [Fintype.card_fun, Fintype.card_bool]
  have n : Fintype.card Site = 9 := by decide
  rw [n]
  decide

end ClockNetwork.StillModel
