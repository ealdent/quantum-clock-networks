import Formal.ClockExchangeReadProbability

/-!
Choose a positive delay from the spectrum alone. Every
nonzero local gap then gives a nonzero sine. A single
reader therefore works for all sensitive states, without
locating a transition in advance.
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

def Short (F : Z → ℝ) (s : ℝ) :=
  0 < s ∧ ∀ i j, |angle F s i j| < π

def span (F : Z → ℝ) := ∑ p : Z × Z, |F p.1 - F p.2|
def setting (F : Z → ℝ) := π / (1 + span F)

theorem short (F : Z → ℝ) : Short F (setting F) := by
  have a : 0 ≤ span F := sum_nonneg fun _ _ => abs_nonneg _
  have b : 0 < setting F := by unfold setting;positivity
  refine ⟨b,fun i j => ?_⟩
  have e : |F i - F j| ≤ span F :=
    single_le_sum (f := fun p : Z × Z => |F p.1 - F p.2|)
      (fun _ _ => abs_nonneg _) (mem_univ (i,j))
  rw [angle,abs_mul,abs_of_pos b,setting,← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity : 0 < 1+span F)).mpr (by
    nlinarith only [pi_pos,mul_le_mul_of_nonneg_right e pi_pos.le])

omit [Fintype Z] in
theorem active (d : Short F s) (i j : Z) (e : F i ≠ F j) :
    sin (angle F s i j) ≠ 0 := by
  have b : angle F s i j ≠ 0 := mul_ne_zero (sub_ne_zero.mpr e) d.1.ne'
  rcases lt_or_gt_of_ne b with l|l
  · have k := sin_pos_of_pos_of_lt_pi (neg_pos.mpr l)
      (lt_of_le_of_lt (neg_le_abs _) (d.2 i j))
    rw [sin_neg] at k
    exact (neg_pos.mp k).ne
  exact (sin_pos_of_pos_of_lt_pi l (lt_of_le_of_lt (le_abs_self _) (d.2 i j))).ne'

theorem iff_positive (ρ : Mat Z) (d : Short F s) :
    0 < contrast F ρ s ↔ ∃ i j, ρ i j ≠ 0 ∧ F i ≠ F j := by
  constructor
  · intro k
    by_contra! a
    apply k.ne'
    refine sum_eq_zero fun ⟨i,j⟩ _ => ?_
    by_cases e : ρ i j = 0
    · simp [signal,e]
    simp [signal,angle,a i j e]
  rintro ⟨i,j,e,b⟩
  exact sum_pos' (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    ⟨(i,j),mem_univ _,mul_pos (abs_pos.mpr (active d i j b)) (sq_pos_of_pos (norm_pos_iff.mpr e))⟩

end ClockNetwork.ExchangeRead
