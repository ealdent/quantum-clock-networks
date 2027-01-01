import ModularTime.AreaShared
import ModularTime.AreaRotation
import ModularTime.AreaPointer

/-! Assembly on the probability space of schedules. The conditional
expectations can come from continuous pointer outputs. The cut generator
error is distinct from the centered schedule and additive pointer noise. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Real Finset Meter
set_option maxHeartbeats 900000

variable {Ω : Type*} [Fintype Ω] {P A F U M T G : Ω → ℝ} {J C : ℝ}

/-- A is the sum of squared coefficients. U and M account for the
off-vacuum transition and linear energy terms. T is the remaining
second moment and G the clipped error bound for the whole score. -/
theorem assemble (hJ : 0 ≤ J) (hP : ∀ x, 0 ≤ P x)
    (hA : ∑ x, P x*A x ≤ C*J) (hU : ∑ x, P x*(U x)^2 ≤ C*J)
    (hM : ∑ x, P x*M x ≤ C) (hT : ∑ x, P x*T x ≤ C*J)
    (hF : ∀ x, F x ≤ 8*A x + 16*(U x)^2 + 7*J*M x)
    (hG : ∀ x, G x ≤ 2*F x + 2*T x) :
    ∑ x, P x*G x ≤ 64*C*J := by
  calc
    _ ≤ ∑ x, (16*(P x*A x) + 32*(P x*(U x)^2) + 14*J*(P x*M x) + 2*(P x*T x)) := by
      apply sum_le_sum
      intro x _
      linarith only [mul_le_mul_of_nonneg_left (hF x) (hP x),
        mul_le_mul_of_nonneg_left (hG x) (hP x)]
    _ ≤ _ := by
      simp only [sum_add_distrib,← mul_sum]
      linarith only [hA,hU,mul_le_mul_of_nonneg_left hM hJ,hT]

variable {ι : Type*} [Fintype ι] {m b : ℕ} {h n d c u : ι → ℝ} {E : ℝ} {e : Panel m ι}

/-- The normalized defect and occupation sums on the actual slot
schedule. No bound on e at any single address is assumed. -/
theorem panel_risk (hm : 0 < (m:ℝ)) (hb : 0 < (b:ℝ))
    (hn : n ∈ feasible m ((m:ℝ)*b)) (hh : ∀ i, 1 ≤ h i)
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, 0 < u i)
    (hE : ∀ i, u i*d i = E) (hp : 0 ≤ E) (he : ∀ j, 0 ≤ e j)
    (hs : ∑ j, u j.2*e j ≤ m*E) (hJ : J = signal h d c n) (hj : 0 < J)
    (hC : 1 ≤ C) (A F T G : Schedule m b ι → ℝ)
    (hA : ∑ x, prob n x*A x ≤ C*J) (hT : ∑ x, prob n x*T x ≤ C*J)
    (hF : ∀ x, F x ≤ 8*A x + 16*C*(score (q h d c n) (fun j => defect (e j)) x)^2 +
      7*J*C*score (q h d c n) e x)
    (hG : ∀ x, G x ≤ 2*F x + 2*T x) :
    (∑ x, prob n x*G x)/J^2 ≤ 64*C/J := by
  obtain ⟨hl,hq⟩ := shared hm hb hn hh hc hd hu hE hp he hs
  have hp₁ := zero_le_one.trans hC
  let U (x : Schedule m b ι) := √C*score (q h d c n) (fun j => defect (e j)) x
  let M (x : Schedule m b ι) := C*score (q h d c n) e x
  rw [div_le_iff₀ (sq_pos_of_pos hj),show 64*C/J*J^2 = 64*C*J by field_simp]
  refine assemble (U:=U) (M:=M) (F:=F) hj.le (prob_nonneg hm hb hn) hA ?_ ?_ hT ?_ hG
  · simp only [U,mul_pow,Real.sq_sqrt hp₁,mul_left_comm (prob _ _) C]
    rw [← mul_sum,hJ]
    exact mul_le_mul_of_nonneg_left hq hp₁
  · simp only [M,mul_left_comm (prob _ _) C]
    rw [← mul_sum]
    exact mul_le_of_le_one_right hp₁ hl
  · intro x
    unfold U M
    rw [mul_pow,Real.sq_sqrt hp₁]
    linarith only [hF x]

end ModularTime.Gowdy.Design.Charge
