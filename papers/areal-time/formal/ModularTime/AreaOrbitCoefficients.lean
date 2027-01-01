import ModularTime.AreaOrbitAngle

/-! Each oscillator only costs a first occupation moment in the
angular series estimate. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset Filter Topology
set_option maxHeartbeats 1050000
variable {r A : ℝ}

def rapid (A : ℝ) := A/(1+√(1+A^2))

theorem rapid_eq (A : ℝ) :
    |rapid A| < 1 ∧ 2*rapid A/(1-(rapid A)^2) = A ∧
      4*(rapid A)^2/(1-(rapid A)^2) = 2*(√(1+A^2)-1) := by
  let w := √(1+A^2)
  have hp : 0 < w := by unfold w; positivity
  have hw : w^2 = 1+A^2 := sq_sqrt (by positivity)
  have hz : 0 < 1+w := by positivity
  have ha : |A| < 1+w := by
    have h : |A| ≤ w := by
      apply le_of_sq_le_sq _ hp.le
      rw [sq_abs,hw]
      linarith
    linarith
  have hr : |rapid A| < 1 := by
    unfold rapid
    rw [abs_div,abs_of_pos hz]
    exact (div_lt_one hz).mpr ha
  have ht : 0 < 1-(rapid A)^2 := by nlinarith only [(abs_lt.mp hr).1,(abs_lt.mp hr).2]
  refine ⟨hr, ?_, ?_⟩
  · rw [div_eq_iff ht.ne']
    change 2*(A/(1+w)) = A*(1-(A/(1+w))^2)
    field_simp
    linarith only [congrArg (A*·) hw]
  rw [div_eq_iff ht.ne']
  change 4*(A/(1+w))^2 = 2*(w-1)*(1-(A/(1+w))^2)
  field_simp
  linarith only [hw,congrArg (w*·) hw]

theorem mode_energy (hr : |r| < 1) (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    ∑ k ∈ s, (k:ℝ)^2 * mode r k ^ 2 ≤ 4*r^2/(1-r^2) := by
  have hh : r^2 < 1 := by nlinarith only [(abs_lt.mp hr).1,(abs_lt.mp hr).2]
  have hm (k : ℕ) (hk : k ∈ s) : (k:ℝ)^2 * mode r k ^ 2 ≤ 4*(r^2)^k := by
    have hp : (k:ℝ) ≠ 0 := by exact_mod_cast (hs _ hk).ne'
    rw [mode,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hp)]
    have he : ((-r)^k)^2 = (r^k)^2 := by rw [← pow_mul, mul_comm k,
      pow_mul,neg_sq,← pow_mul,mul_comm,pow_mul]
    rw [← pow_mul,mul_comm 2 k,pow_mul]
    nlinarith only [he,sq_nonneg (r^k+(-r)^k)]
  have hg := hasSum_geometric_of_lt_one (sq_nonneg r) hh
  have hl := hg.summable.sum_le_tsum (insert 0 s) (fun _ _ => by positivity)
  have hn : 0 ∉ s := fun h => (lt_irrefl _) (hs 0 h)
  rw [hg.tsum_eq,sum_insert hn,pow_zero] at hl
  refine (sum_le_sum hm).trans ?_
  rw [← mul_sum, show 4*r^2/(1-r^2) = 4*((1-r^2)⁻¹-1) by
    have hp : 0 < 1-r^2 := by linarith
    field_simp
    ring]
  linarith

theorem score_energy (A : ℝ) (s : Finset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    ∑ k ∈ s, (k:ℝ)^2 * ‖mode (rapid A) k‖^2 ≤ 2*(√(1+A^2)-1) := by
  simp_rw [Real.norm_eq_abs,sq_abs]
  exact (mode_energy (rapid_eq A).1 s hs).trans_eq (rapid_eq A).2.2

end ModularTime.Gowdy.Typical
