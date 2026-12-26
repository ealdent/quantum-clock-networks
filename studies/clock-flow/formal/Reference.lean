import ClockFlow.Moving

/-! The testing circle from the incident vector to minus the outgoing vector.
The antipodal case with zero deflection needs no testing circle. -/
noncomputable section
namespace ClockFlow.Transport
open Real Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : E} {n : ℝ}

theorem constant_circle (h : ‖a‖ = 1) :
    Circle (fun _ => a) (fun _ => 0) 0 :=
  ⟨fun x => hasDerivAt_const x _, fun _ => h, fun _ => by simp⟩

theorem rotating_circle (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (perp : inner ℝ a b = 0) (n : ℝ) :
    Circle (fun x => cos (n*x) • a + sin (n*x) • b)
      (fun x => (-sin (n*x)*n) • a + (cos (n*x)*n) • b) n := by
  have k (x y : ℝ) : ‖x • a + y • b‖^2 = x^2+y^2 := by
    simp [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,ha,hb,perp]
  constructor
  · intro x
    have p : HasDerivAt (fun y => n*y) n x := by
      simpa using (hasDerivAt_id' x).const_mul n
    exact (p.cos.smul_const a).add (p.sin.smul_const b)
  · intro x
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [k,cos_sq_add_sin_sq,one_pow]
  · intro x
    rw [k,mul_pow,mul_pow,neg_sq,← add_mul,sin_sq_add_cos_sq,one_mul]

theorem bridge (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (w : cos n = inner ℝ a b) (p : 0 ≤ n) (r : n < π) :
    ∃ y u : ℝ → E, Circle y u n ∧ y 0 = a ∧ y 1 = b := by
  rcases p.eq_or_lt with l|l
  · subst n
    have h : a = b := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [norm_sub_sq_real,← w,cos_zero,ha,hb]
      norm_num
    exact ⟨_,_,constant_circle ha,rfl,h⟩
  have s := (sin_pos_of_pos_of_lt_pi l r).ne'
  let e := (sin n)⁻¹ • (b - cos n • a)
  have h : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    dsimp [e]
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ha,hb,real_inner_smul_right,
      real_inner_comm a b,← w,inv_pow,inv_mul_eq_div,div_eq_iff (pow_ne_zero _ s)]
    nlinarith [sin_sq_add_cos_sq n]
  have pa : inner ℝ a e = 0 := by
    dsimp [e]
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,← w,
      real_inner_self_eq_norm_sq,ha]
    ring
  refine ⟨_,_,rotating_circle ha h pa n,by simp,?_⟩
  rw [mul_one,show sin n • e = b - cos n • a from smul_inv_smul₀ s _, add_sub_cancel]

end ClockFlow.Transport
