import HalfFock

/-! # Gaussian bounds for powers on the polynomial domain -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

def variance (f : R) : ℝ := avg (f*f)

theorem variance_nonneg (f : R) : 0 ≤ variance f := by
  by_cases h : f = 0
  · simp [h,variance]
  · simpa only [variance,pow_two] using (Weight.lapse_square_pos h).le

theorem B_self (f : R) : B f f = (variance f : ℂ) := rfl

theorem adj_pow (p : P) (n : ℕ) : adj (p^n) = adj p ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; simpa only [map_one,lit_one] using adj_lit 1
  | succ n ih => rw [pow_succ,pow_succ,adj_mul,ih]

theorem d_power (f g : R) (n : ℕ) :
    d g (field f ^ (n+1)) = (((n:ℂ)+1) * B f g) • field f ^ n := by
  induction n with
  | zero => simp [d_field,← lit_mul]
  | succ n ih =>
    rw [pow_succ',d_step,ih,mul_smul_comm,← pow_succ',← add_smul]
    congr 1
    push_cast
    ring

theorem norm_power (f : R) (n : ℕ) :
    (‖embed (field f ^ n)‖^2 : ℝ) = (expect (field f ^ (2*n))).re := by
  have e := InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) (embed (field f ^ n))
  rw [embed_inner,form_apply,adj_pow,adj_field,← pow_add,← two_mul] at e
  exact e

theorem norm_power_succ (f : R) (n : ℕ) :
    ‖embed (field f ^ (n+1))‖^2 =
      (2*(n:ℝ)+1) * variance f * ‖embed (field f ^ n)‖^2 := by
  rw [norm_power,norm_power,show 2*(n+1)=2*n+1+1 by omega,
    pow_succ',stein,d_power,map_smul,smul_eq_mul,B_self]
  have h : ((↑(2*n:ℕ) : ℂ)+1) * variance f = (((2*(n:ℝ)+1)*variance f : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h,Complex.re_ofReal_mul]

theorem power_transfer (p q : P) (f : R) (n : ℕ) :
    ⟪embed (field f ^ n * p),embed q⟫_ℂ = ⟪embed p,embed (field f ^ n * q)⟫_ℂ := by
  rw [embed_inner,embed_inner,form_apply,form_apply,adj_mul,adj_pow,adj_field,
    mul_comm (field f ^ n),mul_assoc]

theorem power_bound (p : P) (f : R) (n : ℕ) :
    ‖embed (field f ^ n * p)‖^2 ≤ ‖embed (field f ^ (2*n))‖ * ‖embed (adj p * p)‖ := by
  have e : ⟪embed (field f ^ n * p),embed (field f ^ n * p)⟫_ℂ =
      ⟪embed (field f ^ (2*n)),embed (adj p * p)⟫_ℂ := by
    rw [embed_inner,embed_inner,form_apply,form_apply,adj_mul,adj_pow,adj_pow,adj_field,
      two_mul,pow_add]
    ring_nf
  have k := norm_inner_le_norm (𝕜:=ℂ) (embed (field f ^ (2*n))) (embed (adj p*p))
  rw [← e,inner_self_eq_norm_sq_to_K] at k
  simpa only [norm_pow,RCLike.norm_ofReal,abs_norm] using k

theorem field_bound (p : P) (f : R) :
    ‖embed (field f * p)‖^2 ≤ Real.sqrt 3 * variance f * ‖embed (adj p * p)‖ := by
  have e : ‖embed (field f ^ 2)‖ = Real.sqrt 3 * variance f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (variance_nonneg _))).mp ?_
    rw [norm_power_succ f 1,norm_power_succ f 0,pow_zero,embed_one,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
    ring
  simpa only [Nat.mul_one,pow_one,e] using power_bound p f 1

#print axioms d_power
#print axioms norm_power_succ
#print axioms power_bound
#print axioms field_bound
end ADM.Quantum.HalfFock
