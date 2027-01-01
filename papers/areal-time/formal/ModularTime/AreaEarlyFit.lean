import ModularTime.AreaEarlySelection
import ModularTime.AreaCutoff

/-! Local scalar weights and transfer from a vacuum projection to
an arbitrary state with small total occupation on the chosen set. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Finset Real Meter
set_option maxHeartbeats 1350000

variable {ι : Type*} {s : Finset ι}

def opt (d a : ι → ℝ) (j : ι) := d j/(1+(a j)^2)

theorem fit_equal (d a : ι → ℝ) :
    (∑ j ∈ s, (opt d a j)^2*(1+(a j)^2)) =
      ∑ j ∈ s, opt d a j * d j := by
  refine sum_congr rfl fun j _ => ?_
  unfold opt
  field_simp

theorem fit_best (b d a : ι → ℝ) :
    (∑ j ∈ s, b j*d j)^2 ≤
    (∑ j ∈ s, b j^2*(1+(a j)^2)) * ∑ j ∈ s, opt d a j * d j := by
  have he := sum_mul_sq_le_sq_mul_sq s (fun j => b j*Cov.width (a j))
    (fun j => d j/Cov.width (a j))
  have h₁ (j) : b j*Cov.width (a j)*(d j/Cov.width (a j))=b j*d j := by
    have h := Cov.width_pos (a j)
    field_simp
  have h₂ (j) : (d j/Cov.width (a j))^2=opt d a j * d j := by
    rw [div_pow,Cov.width_sq,opt]
    field_simp
  simpa only [h₁,h₂,mul_pow,Cov.width_sq] using he

theorem transfer_clip {a e : ι → ℝ} {J B n p v : ℝ}
    (hp : 0 < p) (hn : 0 < n) (hj : 0 ≤ J)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ n*a i ≤ B)
    (he : ∀ i ∈ s, 0 ≤ e i)
    (hs : n*(∑ i ∈ s, a i^2) ≤ B^2)
    (h : v ≤ p * (8*(∑ i ∈ s, a i^2) +
        16*(∑ i ∈ s, a i * defect (e i/p))^2 +
        7*J*(∑ i ∈ s, a i * (e i/p)))) :
    n*v ≤ 8*B^2*p+(16*B^2+7*J*B)*(∑ i ∈ s, e i) := by
  have h₁ : n*p*(∑ i ∈ s, a i * defect (e i/p))^2 ≤ B^2*(∑ i ∈ s, e i) := by
    apply le_trans (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq s a
      (fun i => defect (e i/p))) (by positivity : 0 ≤ n*p))
    rw [mul_mul_mul_comm n]
    refine mul_le_mul hs ?_ (by positivity) (sq_nonneg _)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [defect,sq_sqrt (le_min zero_le_one (div_nonneg (he i hi) hp.le))]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans_eq
      (mul_div_cancel₀ _ hp.ne')
  have h₂ : n*p*(∑ i ∈ s, a i * (e i/p)) ≤ B*(∑ i ∈ s, e i) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_mul_mul_comm,mul_div_cancel₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_right (ha i hi).2 (he i hi)
  linarith only [mul_le_mul_of_nonneg_left h hn.le,mul_le_mul_of_nonneg_right hs hp.le,
    h₁,mul_le_mul_of_nonneg_left h₂ hj]

end ModularTime.Gowdy.Early
