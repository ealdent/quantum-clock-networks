import ModularTime.AreaDateArc

/-! Split the even angular density at the last paired cosine. The scalar p
separates the residuals on either side of the required mean. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {k m u z : ℝ}

def residual (k m p z : ℝ) := (z^2-p)*(z-m)*(1+k*z)

theorem unpaired (hk : 0 ≤ k) (hm : 0 ≤ m) (hz : 0 ≤ z) :
    0 ≤ residual k m (m^2) z := by
  rw [residual,show (z^2-m^2)*(z-m)=(z-m)^2*(z+m) by ring]
  positivity

theorem folded (k m p z : ℝ) :
    residual k m p z + residual k m p (-z) = 2*((z^2-p)*(k*z^2-m)) := by
  unfold residual
  ring

theorem separating (hk : 0 < k) (hm : 0 ≤ m) (hu : 0 ≤ u) (hku : k*u ≤ 1) :
    ∃ p : ℝ, (∀ z, u ≤ z → 0 ≤ residual k m p z) ∧
      ∀ z, |z| ≤ u → 0 ≤ residual k m p z+residual k m p (-z) := by
  have hlo : k*u^2 ≤ u := by linarith only [mul_le_mul_of_nonneg_right hku hu]
  rcases le_total m (k*u^2) with ha|ha
  · refine ⟨m/k,?_,?_⟩
    · intro z hz
      have hp : m/k ≤ z^2 := by
        rw [div_le_iff₀ hk,mul_comm]
        exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hz 2) hk.le)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr
        (ha.trans (hlo.trans hz)))) (by have := hu.trans hz; positivity)
    intro z _
    rw [folded,show k*z^2-m=k*(z^2-m/k) by field_simp]
    linarith only [mul_nonneg hk.le (sq_nonneg (z^2-m/k))]
  have he (z : ℝ) (hz : |z| ≤ u) : z^2 ≤ u^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hf (p : ℝ) (hp : u^2 ≤ p) (z : ℝ) (hz : |z| ≤ u) :
      0 ≤ residual k m p z+residual k m p (-z) := by
    rw [folded]
    exact mul_nonneg (by norm_num) (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((he z hz).trans hp)) (sub_nonpos.mpr
        ((mul_le_mul_of_nonneg_left (he z hz) hk.le).trans ha)))
  rcases le_total m u with hm' | hm'
  · refine ⟨u^2,?_,hf _ le_rfl⟩
    intro z hz
    have := hu.trans hz
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu hz 2))
      (sub_nonneg.mpr (hm'.trans hz))) (by positivity)
  exact ⟨m^2,fun _ hz => unpaired hk.le hm (hu.trans hz),
    hf _ (pow_le_pow_left₀ hu hm' 2)⟩

end ModularTime.Gowdy.HistoryReader.Date
