import ModularTime.AreaClockResolution

/-! Two models with the same supremum of the bounded diagnostic.
Both charge a rare mark against the common mean. The second also
limits the fraction of an arbitrary high-excitation component. -/
noncomputable section
namespace ModularTime.Gowdy.Diagnostic
open Set Real
set_option maxHeartbeats 1400000

variable {E Y M π₀ k c : ℝ}

/-- A single spectral line below Y can saturate both the rare mean
constraint and the diagnostic, using a fraction at most 2 M. -/
theorem same_test (hy : 0 < Y) (hm : M ∈ Icc (0:ℝ) (1/2))
    (hk : k ∈ Icc (Y/2) Y) (h : π₀*(M*Y) = E) :
    ∃ f ∈ Icc (0:ℝ) (2*M), f ≤ 1 ∧ π₀*(f*k) = E ∧ f*clipped Y k = M := by
  have hp := (half_pos hy).trans_le hk.1
  refine ⟨M*Y/k,⟨div_nonneg (mul_nonneg hm.1 hy.le) hp.le,?_⟩,?_,?_,?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hk.1 hm.1]
  · rw [div_le_iff₀ hp,one_mul]
    linarith only [hk.1,mul_le_mul_of_nonneg_right hm.2 hy.le]
  · rw [div_mul_cancel₀ _ hp.ne',h]
  rw [clipped,max_eq_right hp.le,min_eq_right ((div_le_one hy).mpr hk.2)]
  field_simp

theorem max_test {b u : ℝ} (hy : 0 < Y) (hp : 0 < π₀) (h : π₀*(M*Y) = E)
    (h₁ : π₀*u ≤ E) (h₂ : Y*b ≤ u) : b ≤ M := by
  apply le_of_mul_le_mul_left _ hy
  apply le_of_mul_le_mul_left _ hp
  rw [mul_comm Y M,h]
  exact (mul_le_mul_of_nonneg_left h₂ hp.le).trans h₁

theorem mixture_risk {f r₀ r₁ d : ℝ} (hf : f ∈ Icc (0:ℝ) (2*M))
    (hp : f ≤ 1) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hr : r₀ ≤ c*M) (hs : r₁ ≤ d) :
    (1-f)*r₀+f*r₁ ≤ (c+2*d)*M := by
  have hm : 0 ≤ M := by linarith only [hf.1,hf.2]
  have h₁ := (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp)).trans
    (mul_le_of_le_one_left (mul_nonneg hc hm) (sub_le_self _ hf.1))
  have h₂ := (mul_le_mul_of_nonneg_left hs hf.1).trans
    (mul_le_mul_of_nonneg_right hf.2 hd)
  linarith only [h₁,h₂]

/-- For p > q and a resource-limited full panel, n = k M^(1/p)
is both the hiding band and the testing band. -/
theorem tradeoff {p q : ℝ} (hk : 0 < k) (hm : 0 < M)
    (hq : 0 < q) (hp : q < p) :
    let n := k*M^(1/p)
    M^(q/p)*n^(p-q) = M*k^(p-q) ∧ M^(q/p)*k^q/n^q = 1 := by
  intro n
  have hp' := hq.trans hp
  unfold n
  rw [Real.mul_rpow hk.le (by positivity),Real.mul_rpow hk.le (by positivity),
    ← Real.rpow_mul hm.le,← Real.rpow_mul hm.le,
    mul_left_comm (M^(q/p)) (k^(p-q)),← Real.rpow_add hm,
    show q/p+(1/p)*(p-q) = 1 by field_simp; ring,
    show 1/p*q = q/p by ring,Real.rpow_one,mul_comm _ M,mul_comm (M^(q/p))]
  exact ⟨rfl,div_self (by positivity)⟩

end ModularTime.Gowdy.Diagnostic
