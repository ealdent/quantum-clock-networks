import Frontiers.path_capacity.extensions.CodeMatrix
import Frontiers.path_capacity.extensions.PairExact

/-! A path of three real pure states in dimension three strictly exceeds the
best possible binary Holevo information at the specified angular budget.
All quantities are in nats. -/
namespace PathCode
open Real Matrix Finset SignalInfo SignalRead
noncomputable section

def prior : Fin 3 → ℝ := ![ends,middle,ends]

theorem prior_pos (i : Fin 3) : 0 < prior i := by
  obtain ⟨a,b⟩ := positive_weights
  fin_cases i <;> simp [prior,a,b]

theorem prior_one : ∑ i, prior i = 1 := by
  simp [prior,Fin.sum_univ_succ]
  linarith [sum_weights]

theorem triple_code :
    ∃ x : SignalLab.Vectors 3 3, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      SignalLab.gram prior x = toComplex code ∧
      cost (pureSignals u) = length ∧ (pureSignals u).chi prior_pos = three := by
  have d (i : Fin 3) : code i i = prior i := by fin_cases i <;> rfl
  obtain ⟨x,u,r,g,h⟩ := real_code prior_pos prior_one spectrum3.1 d
  refine ⟨x,u,r,g,?_,h.trans spectrum3.2⟩
  obtain ⟨a,b⟩ := length_range
  have n : 0 ≤ near := by linarith [near_box.1]
  have l : angle (pureSignals u) 0 1 = length/2 := by
    apply angle_eq (by linarith) (by linarith)
    exact exact_root u prior_pos g n rfl
  have t : angle (pureSignals u) 1 2 = length/2 := by
    apply angle_eq (by linarith) (by linarith)
    apply exact_root u prior_pos g n
    change bridge = Real.sqrt (middle*ends)*near
    rw [bridge,mul_comm middle]
  rw [cost,Fin.sum_univ_two]
  change angle (pureSignals u) 0 1 + angle (pureSignals u) 1 2 = length
  rw [l,t,add_halves]

theorem binary_value : binEntropy ((1-cos length)/2) = two := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,two,small,large,far,
    show 1-(1-cos length)/2=(1+cos length)/2 by ring]

theorem crossing :
    ∃ x : SignalLab.Vectors 3 3, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      SignalLab.gram prior x = toComplex code ∧ cost (pureSignals u) = length ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble 2 E)
        (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i), (∑ i, p i) = 1 → cost R ≤ length →
          R.chi hp + 3/10^13 < (pureSignals u).chi prior_pos := by
  obtain ⟨x,u,r,g,l,h⟩ := triple_code
  refine ⟨x,u,r,g,l,?_⟩
  intro E _ _ _ R p hp sp a
  have b := binary_ceiling length_range.1.le length_range.2.le hp sp R a
  rw [binary_value] at b
  rw [h]
  exact lt_of_le_of_lt (add_le_add b le_rfl) advantage

end
end PathCode
