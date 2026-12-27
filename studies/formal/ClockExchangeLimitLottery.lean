import Formal.ClockExchangeLimitBound

/-!
One common phase choice defeats the entire randomized strategy. The loss of contrast on mixed states applies to the mean over signs and to at least one sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}


def ceiling (ρ : Mat Z) (m : ℕ) := (1+purity ρ*PhaseCircle.constant m)/2
def endpoint (ρ : Mat Z) := 1/2+purity ρ/π

theorem less (h : State ρ) (p : 0 < m) :
    ceiling ρ m < endpoint ρ ∧ endpoint ρ ≤ 1/2+1/π := by
  obtain ⟨a,b,c⟩ := scale h
  unfold ceiling endpoint
  refine ⟨?_,add_le_add_left (div_le_div_of_nonneg_right c pi_pos.le) _⟩
  have u := mul_lt_mul_of_pos_left (PhaseCircle.below p) (a.trans_le b)
  rw [show purity ρ*(2/π) = 2*(purity ρ/π) by ring] at u
  linarith only [u]

theorem target (h : State ρ) (p : 0 < m) (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ)
    {w : I → ℝ} (r : ∀ j, 0 ≤ w j) (q : ∑ j, w j = 1) (F : Z → ℝ) (s : I → ℝ) :
    ExchangeRead.target w F ρ s ≤ ceiling ρ m := by
  have b : (∑ j, w j*ExchangeRead.contrast F ρ (s j)) ≤
      ∑ j, w j*(purity ρ*PhaseCircle.constant m) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (finite h F (s j) p u) (r j)
  rw [← sum_mul,q,one_mul] at b
  exact div_le_div_of_nonneg_right (add_le_add_left b 1) (by norm_num)

theorem lottery (h : State ρ) (p : 0 < m) (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ)
    {w : I → ℝ} (r : ∀ j, 0 ≤ w j) (q : ∑ j, w j = 1) (F : Z → ℝ) (t s : I → ℝ)
    {T : I → Operator (Z × Z)} (g : ∀ j, Effect (T j)) :
    ∃ d, UnitPhases d ∧
      (ExchangeRead.chance w T F (rotate d ρ) t s true +
        ExchangeRead.chance w T F (rotate d ρ) t s false)/2 ≤ ceiling ρ m ∧
      ∃ f, ExchangeRead.chance w T F (rotate d ρ) t s f ≤ ceiling ρ m := by
  have v := target h p u r q F s
  obtain ⟨d,k,y,f,z⟩ := ExchangeRead.lottery h g r q F t s
  exact ⟨d,k,y.trans v,f,z.trans v⟩

theorem absolute (h : State ρ) {w : I → ℝ} (r : ∀ j, 0 ≤ w j) (q : ∑ j, w j = 1)
    (F : Z → ℝ) (t s : I → ℝ) {T : I → Operator (Z × Z)} (g : ∀ j, Effect (T j)) :
    ∃ d, UnitPhases d ∧
      (ExchangeRead.chance w T F (rotate d ρ) t s true +
        ExchangeRead.chance w T F (rotate d ρ) t s false)/2 < endpoint ρ ∧
      ∃ f, ExchangeRead.chance w T F (rotate d ρ) t s f < endpoint ρ := by
  obtain ⟨p,l⟩ := count h
  obtain ⟨d,k,y,f,z⟩ := lottery h p l r q F t s g
  exact ⟨d,k,y.trans_lt (less h p).1,f,z.trans_lt (less h p).1⟩

end ClockNetwork.ExchangeLimit
