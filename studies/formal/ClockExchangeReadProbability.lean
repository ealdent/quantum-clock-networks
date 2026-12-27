import Formal.ClockExchangeReadTrace

/-!
One universal outcome formula holds for every stationary
pure or mixed source. It charges two preparations, keeps
every result and is independent of the unknown phase.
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

def Stationary (H : Z → ℝ) (ρ : Mat Z) := ∀ i j, ρ i j ≠ 0 → H i = H j

theorem contribution (h : State ρ) (l : Stationary H ρ) (F : Z → ℝ) (t s : ℝ)
    (f : Bool) (p : Z × Z) :
    (coeff H F s p * twins F ρ t s f p.swap p).re =
      ToneRead.signed f (signal F ρ s p) := by
  obtain ⟨i,j⟩ := p
  rw [show (i,j).swap = (j,i) from rfl,exchange F h]
  by_cases b : ρ i j = 0
  · cases f <;> simp [signal,b,ToneRead.signed]
  have e := l i j b
  cases f <;>
    simp [signal,coeff,mark,e,ToneRead.signed,Complex.mul_re,Complex.mul_im,
      (ToneRead.components _).2,-Complex.ofReal_pow,-Complex.ofReal_sin]
  all_goals
    rw [← fold (sin (angle F s i j))]
    ring

def win (T : Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :=
  let p := BinaryStates.probability T (twins F ρ t s f)
  if f then p else 1-p

theorem probability (h : State ρ) (l : Stationary H ρ) (F : Z → ℝ) (t s : ℝ) (f : Bool) :
    BinaryStates.probability (reader H F s) (twins F ρ t s f) =
      (1+ToneRead.signed f (contrast F ρ s))/2 := by
  rw [expectation H F s (prepared h F t s f)]
  simp only [contribution h l]
  cases f <;> simp [ToneRead.signed,contrast,sum_neg_distrib]

theorem success (h : State ρ) (l : Stationary H ρ) (F : Z → ℝ) (t s : ℝ) (f : Bool) :
    win (reader H F s) F ρ t s f = (1+contrast F ρ s)/2 := by
  cases f <;> simp [win,probability h l,ToneRead.signed]
  ring

end ClockNetwork.ExchangeRead
