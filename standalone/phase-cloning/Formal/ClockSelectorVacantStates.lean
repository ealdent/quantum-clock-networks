import Formal.ClockSelectorCompetitor

/-!
Unpair the competing states. Their full energy is affine in
the number of vacant cells. Different suffix lengths give
orthogonal states, each perpendicular to the shared clock.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ) (k : Cut m)

def vacant := (wire m X).symm (trial P k)

theorem wired : wire m X (vacant P k) = trial P k := (wire m X).apply_symm_apply _

theorem vacancy_unit : weight (vacant P k) = 1 := by
  rw [← wire_mass,wired,trial_unit]

theorem vacancy_energy (e : k.val < m) :
    energy P a (vacant P k) = total (m+1) δ + (a-δ)*((m:ℝ)-k.val) := by
  rw [split,charge_eq,← wire_dot (vacant P k),← rewire,wired,vacancy_cost P k e,
    eigen_energy _ _ _ (free_trial P k),trial_unit]
  change _ = (m:ℝ)*(2+δ) + _
  ring

theorem vacancy_orth (e : k.val < m) : dot (prepared P (m+1)) (vacant P k) = 0 := by
  rw [← wire_dot,← same_clock,wired,ideal,path,left_sum]
  refine sum_eq_zero fun j _ => ?_
  have h : dot ((track (cell P) m).vec j) (trial P k) = 0 := by
    change dot (tensor (fun r => (cell P).vec (before j r))) (tensor (filled P k)) = 0
    rw [tensor_dot]
    exact prod_eq_zero (mem_univ (⟨k.val,e⟩ : Fin m))
      (by rw [filled,if_neg (lt_irrefl k.val),empty_dot])
  rw [h,mul_zero]

theorem vacancy_distinct (j : Cut m) (p : k.val < j.val) :
    dot (vacant P j) (vacant P k) = 0 := by
  rw [← wire_dot,wired,wired,trial,trial,tensor_dot]
  let i := (⟨k.val,by omega⟩ : Fin m)
  refine prod_eq_zero (mem_univ i) ?_
  rw [filled,filled,if_pos (show i.val < j.val from p),if_neg (lt_irrefl k.val),empty_dot]

end ClockNetwork.Selection
