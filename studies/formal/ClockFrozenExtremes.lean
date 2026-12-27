import Formal.ClockFrozenPairs

/-!
Every occupied spectrum has a lowest level. Both
extremes contribute the square of their total population
when the two levels are distinct. Degenerate labels are
summed before squaring.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Frozen
open Readout Resonance Register Offset Apparatus Grouped

open Epoch BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}
open scoped ComplexOrder
variable {T : Operator Z} {D : Z → Prop} {v : Mat (Z × Z)}

variable {a b : ℝ}

def level (F : Z → ℝ) (ρ : Mat Z) (a : ℝ) :=
  ∑ i, if F i = a then pop ρ i else 0

def Lowest (F : Z → ℝ) (ρ : Mat Z) (a : ℝ) := ∀ i, 0 < pop ρ i → a ≤ F i
def Highest (F : Z → ℝ) (ρ : Mat Z) (b : ℝ) := ∀ i, 0 < pop ρ i → F i ≤ b

theorem lowest (h : State ρ) (F : Z → ℝ) : ∃ a, Lowest F ρ a ∧ 0 < level F ρ a := by
  obtain ⟨i,r⟩ := some_live h
  let u := univ.filter fun j => 0 < pop ρ j
  obtain ⟨z,e,g⟩ := exists_min_image u F ⟨i,mem_filter.mpr ⟨mem_univ i,r⟩⟩
  refine ⟨F z,fun j p => g j (mem_filter.mpr ⟨mem_univ _,p⟩),?_⟩
  apply sum_pos'
  · intro j _
    split_ifs
    · exact (diagonal h j).2
    exact le_rfl
  exact ⟨z,mem_univ _,by rw [if_pos rfl];exact (mem_filter.mp e).2⟩

theorem square (F : Z → ℝ) (ρ : Mat Z) (a : ℝ) :
    level F ρ a ^ 2 = ∑ x : Z × Z, if F x.1 = a ∧ F x.2 = a then
      pop ρ x.1 * pop ρ x.2 else 0 := by
  rw [sq,level,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  split_ifs <;> simp_all

theorem bottom (h : State ρ) (a : ℝ) (u : Lowest F ρ a) :
    burden F ρ (fun x => x = a+a) = level F ρ a ^ 2 := by
  rw [burden,square]
  refine sum_congr rfl fun x _ => ?_
  have h₁ := (diagonal h x.1).2
  have h₂ := (diagonal h x.2).2
  rcases h₁.eq_or_lt with e|e
  · simp [← e]
  rcases h₂.eq_or_lt with k|k
  · simp [← k]
  have p := u _ e
  have q := u _ k
  have m : gather F x = a + a ↔ F x.1 = a ∧ F x.2 = a := by
    unfold gather
    constructor
    · intro b;constructor <;> linarith
    rintro ⟨l,r⟩;rw [l,r]
  simp only [m]

theorem both (h : State ρ) (u : Lowest F ρ a) (v : Highest F ρ b) (w : a < b) :
    burden F ρ (fun x => x = a+a ∨ x = b+b) =
      level F ρ a ^ 2 + level F ρ b ^ 2 := by
  rw [burden,square,square,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (diagonal h x.1).2.eq_or_lt with e|e
  · simp [← e]
  rcases (diagonal h x.2).2.eq_or_lt with k|k
  · simp [← k]
  have p := u _ e
  have q := u _ k
  have g := v _ e
  have l := v _ k
  unfold gather
  split_ifs <;> grind

end ClockNetwork.Frozen
