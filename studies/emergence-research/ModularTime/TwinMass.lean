import ModularTime.Twin

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Arc
variable (P : Arc) {x y z : ℝ}

def line : Fin 4 → ℝ := ![0,P.T-P.d,P.T+P.d,2*P.T]
def portion := (P.T-P.d)*P.d/(2*P.T*(P.T+P.d))
def weights : Fin 4 → ℝ := ![(1-P.portion)/2,(1-P.portion)/2,P.portion/2,P.portion/2]

theorem line_mem (i : Fin 4) : 0 ≤ P.line i ∧ P.line i ≤ 2*P.T := by
  constructor <;> fin_cases i <;> norm_num [line] <;> linarith [P.dpos,P.gap]

theorem unique : Function.Injective P.line := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [line] at * <;> linarith [P.gap,P.dpos]

theorem line_eq (i : Fin 4) : P.slack (P.line i) = 0 := by
  rw [P.equality (P.line_mem i).1 (P.line_mem i).2]
  fin_cases i <;> simp [line]

theorem proportion : 0 < P.portion ∧ P.portion < 1 := by
  have j := P.Tpos
  have e := P.dpos
  have a := sub_pos.mpr P.gap
  unfold portion
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos j])⟩

theorem positive_mass (i : Fin 4) : 0 < P.weights i := by
  fin_cases i <;> simp [weights] <;> linarith [P.proportion.1,P.proportion.2]

theorem weights_sum : ∑ i, P.weights i = 1 := by
  rw [Fin.sum_univ_four]
  simp [weights]
  ring

theorem line_balance : ∑ i, P.weights i*P.line i^2 = P.T*mean P.line P.weights := by
  have b := P.Tpos
  have j := P.dpos
  rw [mean,Fin.sum_univ_four,Fin.sum_univ_four]
  simp [line,weights,portion]
  field_simp
  ring

theorem line_null (h : P.twin) : null P.line P.weights := by
  have r : ∀ x : ℝ, cos (0-x) = cos x := by simp
  have j : ∀ x : ℝ, sin (0-x) = -sin x := by simp
  apply null_of_rotated 0
  · simp only [r]
    rw [Fin.sum_univ_four]
    simp [line,weights,P.pair h,P.opposite_cos h]
  simp only [j]
  rw [Fin.sum_univ_four]
  simp [line,weights,P.pair h,P.opposite_sin h]

theorem four {α p : ℝ} (a : 0 < α) (b : 0 < p) (l : p < 1)
    (h : P.twin) (v : α/p < P.threshold) :
    ∃ s, 0 < s ∧ Extra.setup (energy P.line s) P.weights α p 2 :=
  P.realizes a b l v (fun i => (P.line_mem i).1) P.positive_mass P.weights_sum
    (P.line_null h) P.line_eq P.line_balance

end Arc

end Bandwidth

end ModularTime.Krylov
end
