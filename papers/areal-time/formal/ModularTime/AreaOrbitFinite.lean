import ModularTime.AreaOrbitFeasible

/-! Splitting at a resource-constrained band. The high frequencies
left to the comparison have information at most C times the optimal
value. A hard bandwidth needs no tail estimate. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset
set_option maxHeartbeats 1080000
variable {N : ℕ} {J Y : ℕ → ℝ} {C Z : ℝ}

theorem crossing (hN : 1 ≤ N) (hY : Y 1 = 1)
    (hC : 0 ≤ C) (hd : ∀ n ∈ Ico 1 N, J n ≤ C * J (n+1))
    (hz : 1 ≤ Z) (hu : ∀ n ∈ Icc 1 N, min (Y n) (J n) ≤ Z) :
    ∃ n ∈ Icc 1 N, Y n ≤ Z ∧ (n = N ∨ J n ≤ C*Z) := by
  let r := (Icc 1 N).filter (fun i => Y i ≤ Z)
  have he : r.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hN⟩,hY.le.trans hz⟩⟩
  let n := r.max' he
  obtain ⟨hn,h⟩ := mem_filter.mp (show n ∈ r from max'_mem _ he)
  refine ⟨n,hn,h,?_⟩
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  rcases hb.eq_or_lt with h1|h1
  · exact Or.inl h1
  have hk : n+1 ∈ Icc 1 N := mem_Icc.mpr ⟨ha.trans (Nat.le_succ _),h1⟩
  have hh : J (n+1) ≤ Z := by
    rcases min_le_iff.mp (hu _ hk) with h2|h2
    · have h3 : n+1 ∈ r := mem_filter.mpr ⟨hk,h2⟩
      exact False.elim (Nat.not_succ_le_self n (le_max' _ _ h3))
    exact h2
  exact Or.inr ((hd n (mem_Ico.mpr ⟨ha,h1⟩)).trans (mul_le_mul_of_nonneg_left hh hC))

theorem resource_step {m q t : ℝ} (hm : 0 ≤ m) (hq : 0 ≤ q) (ht : 1 ≤ t) :
    m/t^q ≤ 2^q * (m/(t+1)^q) := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := rpow_le_rpow (by positivity : 0 ≤ t+1) (show t+1 ≤ 2*t by linarith) hq
  rw [mul_rpow (by positivity) hp.le] at he
  linarith only [mul_le_mul_of_nonneg_left he hm]

theorem compare_tail {Z ε h : ℝ} (hz : 0 < Z) (he : 0 < ε)
    {j : ℝ} (hj : j ≤ C*Z*ε) :
    (h/√Z)^2 * (j/ε) ≤ h^2*C := by
  rw [div_pow,sq_sqrt hz.le,div_mul_div_comm,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg h)]

end ModularTime.Gowdy.Typical
