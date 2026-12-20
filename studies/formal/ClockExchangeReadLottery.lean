import Formal.ClockExchangeReadSingle

/-!
Allow the apparatus to draw a ticket, choose both offsets
and choose any binary effect. One bad common phase choice
works against the entire lottery. The exchange reader on
each ticket realizes the weighted average contrast.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def chance (w : J → ℝ) (T : J → Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z)
    (t s : J → ℝ) (f : Bool) := ∑ j, w j * win (T j) F ρ (t j) (s j) f

def target (w : J → ℝ) (F : Z → ℝ) (ρ : Mat Z) (s : J → ℝ) :=
  (1 + ∑ j, w j * contrast F ρ (s j))/2

variable {w : J → ℝ} {T : J → Operator (Z × Z)}

theorem attains (h : State ρ) (a : Stationary H ρ) (u : ∑ j, w j = 1)
    (F : Z → ℝ) (t s : J → ℝ) (f : Bool) {d : Z → ℂ} (e : UnitPhases d) :
    chance w (fun j => reader H F (s j)) F (rotate d ρ) t s f = target w F ρ s := by
  simp only [chance,target,same_win h a _ _ _ _ e,← mul_div_assoc,mul_add,mul_one,
    ← sum_div,sum_add_distrib,u]

theorem lottery (h : State ρ) (a : ∀ j, Effect (T j)) (r : ∀ j, 0 ≤ w j)
    (u : ∑ j, w j = 1) (F : Z → ℝ) (t s : J → ℝ) :
    ∃ d, UnitPhases d ∧
      (chance w T F (rotate d ρ) t s true + chance w T F (rotate d ρ) t s false)/2 ≤
        target w F ρ s ∧ ∃ f, chance w T F (rotate d ρ) t s f ≤ target w F ρ s := by
  let g := fun (k : Key Z) (j : J) =>
    BinaryStates.probability (T j) (twins F (rotate (code k) ρ) (t j) (s j) true) -
    BinaryStates.probability (T j) (twins F (rotate (code k) ρ) (t j) (s j) false)
  have b : ∑ k, ∑ j, w j * g k j ≤
      (Fintype.card (Key Z):ℝ) * ∑ j, w j * contrast F ρ (s j) := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_sum,mul_left_comm _ (w j)]
    exact mul_le_mul_of_nonneg_left
      (averaged_bound h (a j) unit_code (cleared ρ) F (t j) (s j)) (r j)
  obtain ⟨k,e⟩ := some_le (g:=fun k => ∑ j, w j * g k j) b
  refine ⟨code k,unit_code k,?_⟩
  have p :
      (chance w T F (rotate (code k) ρ) t s true + chance w T F (rotate (code k) ρ) t s false)/2 ≤
        target w F ρ s := by
    simp only [chance,win,target,Bool.false_eq_true,if_true,if_false,mul_sub,mul_one,
      sum_sub_distrib,u]
    simp only [g,mul_sub,sum_sub_distrib] at e
    linarith
  refine ⟨p,?_⟩
  by_contra! v
  linarith only [p,v true,v false]

end ClockNetwork.ExchangeRead
