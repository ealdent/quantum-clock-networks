import GowdyOrbitPilotBase

/-! # Uniform bounds for the extra finite signal at every truncation -/
noncomputable section
namespace ADM.Gowdy.OrbitPilot
open OrbitPack OrbitMeter UV Finset Filter
open Real (sin cos)
open scoped Topology BigOperators
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3100
set_option maxRecDepth 3100

variable {X Y X' Y' : ℕ → ℝ} {S W : Finset ℕ} {i : ℕ} {R C ε : ℝ}

/-- The disturbance is supported on the missing harmonics of the design,
regardless of which finite set is used to measure it. -/
theorem weighted_disturbance (S T : Finset ℕ) (X Y : ℕ → ℝ) (R : ℝ)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ T, w i * (Xnew S X Y R i - X i)^2) ≤ (∑ i ∈ S, w i) / R^2 := by
  calc
    _ ≤ ∑ i ∈ T, if i ∈ S then w i / R^2 else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        by_cases h : X i = 0 ∧ Y i = 0
        · rw [(inserted hi h.1 h.2 R).1,h.1,sub_zero,div_pow,one_pow,
            ←mul_div_assoc,mul_one]
        rw [(unchanged h S R).1,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
        exact div_nonneg (hw i) (sq_nonneg _)
      rw [if_neg hi,(outside hi X Y R).1,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    _ = (∑ i ∈ T ∩ S, w i) / R^2 := by rw [sum_ite_mem,sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hw i)) (sq_nonneg _)

theorem disturbance (S T : Finset ℕ) (X Y : ℕ → ℝ) (R : ℝ) :
    budget T (Xnew S X Y R - X) (Ynew S X Y R - Y) ≤ pilotBudget S / R^2 := by
  simpa [budget,pilotBudget,Ynew] using weighted_disturbance S T X Y R
    (fun i => (freq i)^2) (fun i => sq_nonneg _)

theorem x_disturbance (S T : Finset ℕ) (X Y : ℕ → ℝ) (R : ℝ) :
    (∑ i ∈ T, (Xnew S X Y R i - X i)^2) ≤ (S.card:ℝ) / R^2 := by
  simpa using weighted_disturbance S T X Y R (fun _ => 1) (fun _ => zero_le_one)

/-- No energy cross term arises at a previously silent site. -/
theorem budget_add (S T : Finset ℕ) (X Y : ℕ → ℝ) (R : ℝ) :
    budget T (Xnew S X Y R) (Ynew S X Y R) = budget T X Y +
      budget T (Xnew S X Y R - X) (Ynew S X Y R - Y) := by
  unfold budget
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Ynew,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  by_cases h : X i = 0 ∧ Y i = 0
  · simp [h.1,h.2]
  simp [(unchanged h S R).1]

theorem budget_le (S T : Finset ℕ) (X Y : ℕ → ℝ) (R : ℝ) :
    budget T (Xnew S X Y R) (Ynew S X Y R) ≤ budget T X Y + pilotBudget S / R^2 := by
  rw [budget_add]
  exact add_le_add_left (disturbance S T X Y R) _

theorem budget_bound (S : Finset ℕ) (hC : ∀ T, budget T X Y ≤ C)
    (hR : 1 ≤ R) (T : Finset ℕ) :
    budget T (Xnew S X Y R) (Ynew S X Y R) ≤ C + pilotBudget S := by
  exact (budget_le S T X Y R).trans (add_le_add (hC T)
    (div_le_self (pilotBudget_nonneg _) (one_le_pow₀ hR)))

theorem disturbance_zero (S : Finset ℕ) (T : ℝ → Finset ℕ) (X Y : ℕ → ℝ) :
    Tendsto (fun R => budget (T R) (Xnew S X Y R - X) (Ynew S X Y R - Y))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ => budget_nonneg _ _ _)
    (fun R => disturbance S (T R) X Y R)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))

#print axioms weighted_disturbance
#print axioms disturbance
#print axioms x_disturbance
#print axioms budget_add
#print axioms budget_le
#print axioms budget_bound
#print axioms disturbance_zero

end ADM.Gowdy.OrbitPilot
