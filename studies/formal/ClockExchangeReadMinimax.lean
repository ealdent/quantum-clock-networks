import Formal.ClockExchangeReadKeys

/-!
An explicit least favorable finite average proves optimality
for a specified experiment. It handles every binary effect
on these two inputs, at a fixed delay and even at a known
origin, when arbitrary common diagonal phases are unknown.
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

theorem some_le {c : ℝ} [Nonempty J] {g : J → ℝ}
    (b : ∑ k, g k ≤ (Fintype.card J:ℝ)*c) : ∃ k, g k ≤ c := by
  by_contra! e
  have h := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => e i)
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  exact h.not_ge b

def fair (M : Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) :=
  (win M F ρ t s true + win M F ρ t s false)/2

theorem some_sign (M : Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) :
    ∃ f, win M F ρ t s f ≤ fair M F ρ t s := by
  by_contra! e
  unfold fair at *
  linarith only [e true,e false]

theorem alternative [Nonempty J] {d : J → Z → ℂ} (h : State ρ) (a : Effect M)
    (p : ∀ k, UnitPhases (d k)) (g : Clears d ρ) (F : Z → ℝ) (t s : ℝ) :
    ∃ k, fair M F (rotate (d k) ρ) t s ≤ (1+contrast F ρ s)/2 := by
  obtain ⟨k,e⟩ := some_le (g := fun k =>
    BinaryStates.probability M (twins F (rotate (d k) ρ) t s true) -
    BinaryStates.probability M (twins F (rotate (d k) ρ) t s false))
    (averaged_bound h a p g F t s)
  refine ⟨k,?_⟩
  simp only [fair,win,if_true,Bool.false_eq_true,if_false]
  linarith

theorem minimax (h : State ρ) (a : Stationary H ρ) (F : Z → ℝ) (t s : ℝ) :
    let p := (1+contrast F ρ s)/2
    let T := reader H F s
    (Effect T ∧ Legal H T ∧
      ∀ d, UnitPhases d → ∀ f, win T F (rotate d ρ) t s f = p) ∧
    ∀ M : Operator (Z × Z), Effect M → ∃ d, UnitPhases d ∧
      fair M F (rotate d ρ) t s ≤ p ∧ ∃ f, win M F (rotate d ρ) t s f ≤ p := by
  refine ⟨⟨valid H F s,laws H F s,fun _ u f => same_win h a F t s f u⟩,fun M b => ?_⟩
  obtain ⟨k,g⟩ := alternative h b unit_code (cleared ρ) F t s
  obtain ⟨f,e⟩ := some_sign M F (rotate (code k) ρ) t s
  exact ⟨code k,unit_code k,g,f,e.trans g⟩

end ClockNetwork.ExchangeRead
