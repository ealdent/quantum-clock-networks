import Formal.ClockAbstainOutcomes

/-!
The conclusive rate is positive exactly when an active
transition saturates the population bound. A short delay
works for every such saturated transition.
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

def PerfectPair (F : Z → ℝ) (ρ : Mat Z) :=
  ∃ i j, ρ i j ≠ 0 ∧ ‖ρ i j‖^2 = pop ρ i * pop ρ j ∧ F i ≠ F j

omit [Fintype Z] in
theorem formula (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (x : Z × Z) :
    reward F ρ s x = if strength ρ x = population ρ x then
      population ρ x * (1 - |cos (angle F s x.1 x.2)|) else 0 := by
  rw [reward,cap,wave,(ToneRead.components _).1]

theorem nn (h : State ρ) (F : Z → ℝ) (s : ℝ) (x : Z × Z) :
    0 ≤ reward F ρ s x := by
  rw [formula]
  split_ifs
  · exact mul_nonneg ((data h x).1.trans (data h x).2) (sub_nonneg.mpr (abs_cos_le_one _))
  exact le_rfl

theorem positive (h : State ρ) (F : Z → ℝ) (s : ℝ) :
    0 < rate F ρ s ↔ ∃ i j, ρ i j ≠ 0 ∧ ‖ρ i j‖^2 = pop ρ i * pop ρ j ∧
      sin (angle F s i j) ≠ 0 := by
  constructor
  · intro p
    have m : ∃ x, 0 < reward F ρ s x := by
      by_contra! k
      exact p.not_ge (sum_nonpos fun x _ => k x)
    obtain ⟨⟨i,j⟩,e⟩ := m
    rw [formula] at e
    split at e
    next g =>
      have u : 0 < strength ρ (i,j) :=
        g.symm ▸ pos_of_mul_pos_left e (sub_nonneg.mpr (abs_cos_le_one _))
      have v := pos_of_mul_pos_right e ((data h _).1.trans (data h _).2)
      refine ⟨i,j,?_,g,?_⟩
      · intro k;simp [strength,k] at u
      intro k
      have m := sin_sq_add_cos_sq (angle F s i j)
      change 0 < 1 - |cos (angle F s i j)| at v
      rw [k,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← sq_abs] at m
      nlinarith [abs_nonneg (cos (angle F s i j))]
    exact (lt_irrefl _ e).elim
  rintro ⟨i,j,g,p,q⟩
  have u : 0 < strength ρ (i,j) := sq_pos_of_pos (norm_pos_iff.mpr g)
  have b : strength ρ (i,j) = population ρ (i,j) := p
  refine sum_pos' (fun x _ => nn h F s x) ⟨(i,j),mem_univ _,?_⟩
  rw [formula,if_pos b]
  apply mul_pos (b ▸ u)
  have m := sin_sq_add_cos_sq (angle F s i j)
  change 0 < 1-|cos (angle F s i j)|
  rw [← sq_abs (cos _)] at m
  nlinarith [sq_pos_of_ne_zero q]

theorem short (h : State ρ) (a : Short F s) : 0 < rate F ρ s ↔ PerfectPair F ρ := by
  rw [positive h]
  constructor
  · rintro ⟨i,j,u,g,e⟩
    exact ⟨i,j,u,g,fun k => e (by simp [angle,k])⟩
  rintro ⟨i,j,u,g,e⟩
  exact ⟨i,j,u,g,ExchangeRead.active a i j e⟩

end ClockNetwork.Abstain
