import Formal.ClockExchangeLimitOrthogonal

/-!
Compare the two-input robust decision value with m calibrated single-input readings, each separated by twice the signed delay.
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
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}


def date (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (j : Fin m) :=
  shifted F ρ (2*j.val*s)

def Ticks (m : ℕ) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :=
  ∀ i j : Fin m, i ≠ j → date F ρ s i * date F ρ s j = 0

theorem state (h : State ρ) (F : Z → ℝ) (s : ℝ) (k : Fin m) :
    State (date F ρ s k) :=
  ExchangeRead.rotate_state h (fun _ => ToneRead.unit _)

theorem after (h : State ρ) (g : l < k)
    (c : ∀ j : ℕ, 0 < j → j < m → (shifted F ρ (2*j*s) * ρ).trace.re = 0) :
    date F ρ s k * date F ρ s l = 0 := by
  have v : l.val < k.val := g
  let n := k.val-l.val
  have w : n < m := lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
  have b : State (shifted F ρ (2*n*s)) := ExchangeRead.rotate_state h (fun _ => ToneRead.unit _)
  have u := (orthogonal b.positive h.positive).mp (c n (Nat.sub_pos_of_lt v) w)
  have t := common F (2*l.val*s) u
  have a : (n:ℝ) + l.val = k.val := by exact_mod_cast Nat.sub_add_cancel v.le
  rw [compose,show 2*(n:ℝ)*s+2*l.val*s = 2*k.val*s by linear_combination 2*s*a] at t
  exact t

theorem tick_test (h : State ρ) (p : 0 < m) :
    Ticks m F ρ s ↔
      ∀ j : ℕ, 0 < j → j < m → (shifted F ρ (2*j*s) * ρ).trace.re = 0 := by
  constructor
  · intro g j a b
    have u := g ⟨j,b⟩ ⟨0,p⟩ (fun e => a.ne' (congrArg Fin.val e))
    simp only [date,Nat.cast_zero,mul_zero,zero_mul,zero] at u
    rw [u,Matrix.trace_zero,Complex.zero_re]
  intro c i j e
  rcases lt_or_gt_of_ne e with q|q
  · exact reverse (state h F s j).positive.isHermitian (state h F s i).positive.isHermitian
      (after h q c)
  exact after h q c

theorem ideal (h : State ρ) (F : Z → ℝ) (s : ℝ) (p : 0 < m)
    (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ) :
    ExchangeRead.contrast F ρ s = purity ρ * PhaseCircle.constant m ↔ Ticks m F ρ s :=
  (chord h F s p u).trans (tick_test h p).symm

theorem return_iff (h : State ρ) (F : Z → ℝ) (s : ℝ) (p : 0 < m)
    (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ) :
    Ticks m F ρ s ↔ purity ρ = (m:ℝ)*diagonalMass ρ ∧
      Separated F ρ s ∧ shifted F ρ (2*m*s) = ρ := by
  rw [← ideal h F s p u,equality h F s p u,periodic]

end ClockNetwork.ExchangeLimit
