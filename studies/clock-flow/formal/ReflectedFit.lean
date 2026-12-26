import ClockFlow.SymmetricRows

/-! Solve the finite recurrence from its two endpoints. Reflection
selects the unique solution with equal end values. -/
noncomputable section
namespace ClockFlow.Prediction.Family
open Mirror Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

theorem between (m : ℕ) (i j : ι) {k l : ℕ} (a : k ≤ l) (b : l ≤ m+1) :
    (1-(q^l)^2)*H.diff m i j k = q^(l-k)*(1-(q^k)^2)*H.diff m i j l := by
  induction l, a using Nat.le_induction with
  | base => rw [Nat.sub_self,pow_zero,one_mul]
  | succ l a ih =>
    by_cases z : l = 0
    · have : k = 0 := by omega
      simp [this,diff]
    have u := pow_lt_one₀ H.pos.le H.small z
    have e : 0 < 1-(q^l)^2 := by nlinarith [pow_pos H.pos l]
    apply mul_left_cancel₀ e.ne'
    rw [show l+1-k = l-k+1 by omega,pow_succ q (l-k)]
    linear_combination (1-(q^(l+1))^2)*ih (by omega) +
      q^(l-k)*(1-(q^k)^2)*H.discount m i j (show l ≤ m by omega)

theorem symmetric_value {m n : ℕ} (d : m+1 = 2*n) (i j : ι) {k : ℕ} (a : k ≤ 2*n) :
    (1+q^(2*n))*inner ℝ (H.fit m i) (H.reflect n (H.v j k)) =
      weight q n k * inner ℝ (H.fit m i) (H.reflect n (H.v j 0)) := by
  rw [reflect_def,reflect_def,H.flip _ _ _ a,H.flip _ _ _ (Nat.zero_le _),
    Nat.sub_zero,inner_add_right,inner_add_right,weight]
  have f := H.between m i j a d.ge
  have g := H.between m i j (Nat.sub_le (2*n) k) d.ge
  rw [Nat.sub_sub_self a] at g
  have h := sub_pos.mpr (pow_lt_one₀ H.pos.le H.small (show 2*n ≠ 0 by omega))
  have z : q^(2*n) = q^k*q^(2*n-k) := by rw [← pow_add,Nat.add_sub_of_le a]
  apply mul_left_cancel₀ h.ne'
  simp only [diff,z] at f g ⊢
  linear_combination f+g

theorem reflected_mem {m n : ℕ} (d : m+1 = 2*n) (i : ι) :
    H.reflect n (H.fit m i) ∈ (H.tests n)ᗮ := by
  apply perpendicular
  rintro _ ⟨j,k,h,rfl⟩
  rw [relation,inner_sub_right,real_inner_smul_right,H.self,seed,real_inner_smul_right,
    H.self]
  have e := H.symmetric_value d i j (show k ≤ 2*n by omega)
  have p := H.pos
  field_simp
  linarith

theorem exact_predictor {m n : ℕ} (d : m+1 = 2*n) (i : ι)
    (z : ∀ x ∈ H.extra m, H.testMap n x = 0) :
    H.reflect n (H.fit m i) = (1+q^(2*n)) • H.best n i := by
  rw [← H.joint_fit d i z]
  exact (starProjection_eq_self_iff.mpr (H.reflected_mem d i)).symm

end ClockFlow.Prediction.Family
