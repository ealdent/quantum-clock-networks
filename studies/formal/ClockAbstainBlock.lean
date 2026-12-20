import Formal.ClockAbstainTwirl

/-!
Symmetrize diagonal contributions over the two port
orderings. The resulting local expression is nonnegative
for each detector effect and each sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

def population (ρ : Mat Z) (x : Z × Z) := pop ρ x.1 * pop ρ x.2
def strength (ρ : Mat Z) (x : Z × Z) := ‖ρ x.1 x.2‖^2
def wave (F : Z → ℝ) (s : ℝ) (x : Z × Z) := ToneRead.spin (angle F s x.1 x.2)
def step (F : Z → ℝ) (s : ℝ) (f : Bool) (x : Z × Z) :=
  if f then wave F s x else conj (wave F s x)

def term (M : Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (f : Bool) (x : Z × Z) :=
  reading (population ρ x) (strength ρ x) (centre M x x.swap) (edge M x x.swap) (step F s f x)

omit [Fintype Z] in
theorem unit (F : Z → ℝ) (s : ℝ) (f : Bool) (x : Z × Z) : ‖step F s f x‖ = 1 := by
  cases f <;> simp [step,wave,ToneRead.unit]

omit [Fintype Z] in
theorem undo (F : Z → ℝ) (s : ℝ) (f : Bool) (x : Z × Z) :
    step F s (!f) x = conj (step F s f x) := by cases f <;> simp [step]

omit [Fintype Z] in
theorem swapped (F : Z → ℝ) (s : ℝ) (f : Bool) (x : Z × Z) :
    step F s f x.swap = conj (step F s f x) := by
  have p : angle F s x.swap.1 x.swap.2 = -angle F s x.1 x.2 := by
    simp [angle];ring
  have k : wave F s x.swap = conj (wave F s x) := by rw [wave,wave,p,ToneRead.conj_spin]
  cases f <;> simp [step,k]

theorem data (h : State ρ) (x : Z × Z) :
    0 ≤ strength ρ x ∧ strength ρ x ≤ population ρ x :=
  ⟨sq_nonneg _,Frozen.cauchy h _ _⟩

theorem term_nn (h : State ρ) (g : Effect M) (F : Z → ℝ) (s : ℝ) (f : Bool) (x : Z × Z) :
    0 ≤ term M F ρ s f x :=
  (nonnegative (data h x).1 (data h x).2 (bound g _ _) (unit F s f x)).2

theorem raw_eq (M : Operator (Z × Z)) (h : State ρ) (F : Z → ℝ) (t s : ℝ) (f : Bool)
    (x : Z × Z) :
    raw M (twins F ρ t s f) x =
      population ρ x * (mat M x x).re +
      strength ρ x * (edge M x x.swap * step F s f x).re := by
  obtain ⟨i,j⟩ := x
  have u : ToneRead.spin (ToneRead.signed f (angle F s i j)) = step F s f (i,j) := by
    cases f <;> simp [step,wave,ToneRead.signed,ToneRead.conj_spin]
  rw [raw,ExchangeRead.diagonal,(Frozen.diagonal h i).1,(Frozen.diagonal h j).1,
    show (i,j).swap = (j,i) from rfl,exchange _ h,u]
  simp only [population,strength,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem regroup (M : Operator (Z × Z)) (h : State ρ) (F : Z → ℝ) (t s : ℝ) (f : Bool) :
    ∑ x, raw M (twins F ρ t s f) x = ∑ x, term M F ρ s f x := by
  have e : ∑ x, population ρ x * (mat M x.swap x.swap).re =
      ∑ x, population ρ x * (mat M x x).re := by
    apply Fintype.sum_equiv (Equiv.prodComm Z Z)
    intro x
    rw [population,population,mul_comm (pop ρ x.1)];rfl
  simp only [raw_eq M h,term,reading,centre,← mul_div_assoc,mul_add,← sum_div,
    sum_add_distrib,e]
  ring

end ClockNetwork.Abstain
