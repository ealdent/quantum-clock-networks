import Formal.ClockEpochMinimax

/-!
For every delay, both uncertainty models admit the
same strict yes-or-no criterion for direction. Their
optimal nonzero advantages can differ.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

theorem active (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    0 < contrast F ρ s ↔ ∃ i j, ρ i j ≠ 0 ∧ sin (angle F s i j) ≠ 0 := by
  constructor
  · intro p
    by_contra! h
    apply p.ne'
    refine sum_eq_zero fun ⟨i,j⟩ _ => ?_
    by_cases u : ρ i j = 0
    · simp [ExchangeRead.signal,u]
    simp [ExchangeRead.signal,h i j u]
  rintro ⟨i,j,e,b⟩
  exact sum_pos' (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    ⟨(i,j),mem_univ _,mul_pos (abs_pos.mpr b) (sq_pos_of_pos (norm_pos_iff.mpr e))⟩

theorem silent (h : ¬0 < contrast F ρ s) : shifted F ρ s = shifted F ρ (-s) := by
  ext i j
  rw [entry,entry]
  by_cases b : ρ i j = 0
  · rw [b,mul_zero,mul_zero]
  have a : sin (angle F s i j) = 0 := by
    by_contra k
    exact h ((active F ρ s).mpr ⟨i,j,b,k⟩)
  have e : angle F (-s) i j = -angle F s i j := by rw [angle,angle,mul_neg]
  rw [e]
  congr 1
  apply Complex.ext <;> simp [(ToneRead.components _).1,(ToneRead.components _).2,a]

theorem criterion (h : State ρ) (a : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (s : ℝ) :
    1/2 < result F h s ↔ 0 < contrast F ρ s := by
  constructor
  · intro p
    by_contra g
    have e : twins F ρ 0 s true = twins F ρ 0 s false := by
      simp only [twins,ToneRead.signed,if_true,Bool.false_eq_true,if_false,zero_add,silent g]
    have u := wins h F s 0 true
    have v := wins h F s 0 false
    simp only [win,if_true,Bool.false_eq_true,if_false,e] at u v
    linarith
  intro p
  linarith [exchange_le h a F s]

theorem changes (h : State ρ) (a : ExchangeRead.Stationary H ρ) (d : Short F s) :
    1/2 < result F h s ↔ ∃ i j, ρ i j ≠ 0 ∧ F i ≠ F j := by
  rw [criterion h a,iff_positive ρ d]

end ClockNetwork.Epoch
