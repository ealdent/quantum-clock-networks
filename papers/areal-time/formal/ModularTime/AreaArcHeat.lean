import ModularTime.AreaHeating
import ModularTime.AreaCharge

/-! Heating over the entire field for a real packet. The cross form
is unchanged. The position quadratic form need not have the packet
as an eigenvector. Include its off-diagonal contribution. -/
noncomputable section
namespace ModularTime.Gowdy.Arc
open Real Finset
set_option maxHeartbeats 1200000

variable {P Q M W s t : ℝ}

def change (z P Q M W : ℝ) :=
  ((z^2-1)*Q + 2*(z⁻¹-1)*M + (z⁻¹-1)^2*W*P)/2

theorem balance (hz : 0 < t) (P Q M W : ℝ) :
    (change t P Q M W + change t⁻¹ P Q M W)/2 =
      ((t-t⁻¹)/2)^2*(Q+W*P) + ((t+t⁻¹)/2-1)*(M-W*P) := by
  unfold change
  field_simp
  ring

theorem packet_heat (s P Q M W : ℝ) :
    (change (exp s) P Q M W + change (exp (-s)) P Q M W)/2 =
       sinh s ^ 2*(Q+W*P) + (cosh s-1)*(M-W*P) := by
  rw [Real.exp_neg,balance (exp_pos _),Real.sinh_eq,Real.cosh_eq,Real.exp_neg]

theorem bounds (hP : 0 ≤ P) (hW : 0 ≤ W) (hM : 0 ≤ M) (s Q : ℝ) :
    let d := (change (exp s) P Q M W + change (exp (-s)) P Q M W)/2
    sinh s ^ 2*(Q+W*P/2) ≤ d ∧ d ≤ sinh s ^ 2*(Q+W*P+M/2) := by
  rw [packet_heat]
  have h0 : 0 ≤ cosh s-1 := sub_nonneg.mpr (one_le_cosh _)
  have h1 : cosh s-1 ≤ sinh s ^ 2 / 2 := by
    linarith only [Real.cosh_sq_sub_sinh_sq s,sq_nonneg (cosh s-1)]
  constructor
  · linarith only [mul_nonneg h0 hM,mul_le_mul_of_nonneg_right h1 (mul_nonneg hW hP)]
  · linarith only [mul_nonneg h0 (mul_nonneg hW hP),mul_le_mul_of_nonneg_right h1 hM]

variable {I : Type*} [Fintype I]

def moment (h x : I → ℝ) := ∑ i, h i^2*x i

theorem position_step (x w h : I → ℝ) (c : ℝ) :
    let u := ∑ i, h i*x i
    let v := ∑ i, w i*h i*x i
    (∑ i, w i*(x i + c*h i*u)^2) - (∑ i, w i*x i^2) =
      2*c*u*v + c^2*moment h w*u^2 := by
  intro u v
  unfold v moment
  rw [← sum_sub_distrib,mul_sum _ _ (2*c*u),mul_sum _ _ (c^2),sum_mul,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem cross_fixed (x y h : I → ℝ) (hn : ∑ i, h i^2 = 1) (ht : 0 < t) :
    let u := ∑ i, h i*x i
    let v := ∑ i, h i*y i
    (∑ i, (x i + (t⁻¹-1)*h i*u)*(y i+(t-1)*h i*v)) = ∑ i, x i*y i := by
  intro u v
  have he (i : I) :
      (x i + (t⁻¹-1)*h i*u)*(y i+(t-1)*h i*v) =
        x i*y i + (t⁻¹-1)*u*(h i*y i) + (t-1)*v*(h i*x i)
         + (t⁻¹-1)*(t-1)*u*v*h i^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,hn]
  change (∑ i, x i*y i)+(t⁻¹-1)*u*v+(t-1)*v*u+(t⁻¹-1)*(t-1)*u*v*1 = _
  field_simp
  ring

theorem packet_moments (h k : I → ℝ) (hn : ∑ i, h i^2 = 1) (hk : ∀ i, 1 ≤ k i) :
    let a := moment h (fun i => 1/k i)
    let b := moment h k
    let c := moment h (fun i => k i^2)
    1 ≤ a*b ∧ b^2 ≤ c ∧ b ≤ c ∧ 0 ≤ a := by
  intro a b c
  have hp (i : I) : 0 < k i := one_pos.trans_le (hk i)
  have hu : 0 ≤ a := sum_nonneg (fun i _ => by have := hp i; positivity)
  have h1 : (∑ i, h i^2)^2 ≤ a*b :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (f:=fun i => h i^2*(1/k i)) (g:=fun i => h i^2*k i)
      (fun i _ => by have := hp i; positivity)
      (fun i _ => by have := hp i; positivity)
      (fun i _ => by have := hp i; field_simp)
  rw [hn,one_pow] at h1
  have h2 : b^2 ≤ (∑ i, h i^2)*c :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (f:=fun i => h i^2) (g:=fun i => h i^2*k i^2)
      (fun i _ => sq_nonneg _) (fun i _ => by positivity)
      (fun i _ => by ring)
  rw [hn,one_mul] at h2
  exact ⟨h1,h2,sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (by nlinarith [hk i] : k i ≤ k i^2) (sq_nonneg _)),hu⟩

end ModularTime.Gowdy.Arc
