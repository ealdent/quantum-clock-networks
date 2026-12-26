import ClockFlow.Whiten

/-! A constructive test for an approximately orthogonal chain.
The candidate is a finite linear combination of the measured translates
of a, with a controlled nonzero overlap at the other port. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

open Real
variable {L R : ℕ} {δ ε : ℝ}

def accessible (U : E ≃ₗᵢ[ℝ] E) (a : E) (n : ℕ) : Submodule ℝ E :=
  span ℝ {x | ∃ k : ℤ, 0 ≤ k ∧ k ≤ n ∧ tick U k a = x}

theorem start (U : E ≃ₗᵢ[ℝ] E) (a : E) (n : ℕ) : a ∈ accessible U a n :=
  subset_span ⟨0,le_rfl,by omega,origin _ _⟩

theorem include_trim {d : ℝ} (p : 0 < k) (s : k ≤ L) :
    accessible U (trim U a k d) (L*R) ≤ accessible U a (L*R+L) := by
  apply span_le.mpr
  rintro _ ⟨i,v,w,rfl⟩
  have e : tick U i (trim U a k d) = tick U i a - d • tick U (i+k) a := by
    rw [trim,join,tick,map_sub,map_smul]
    rfl
  rw [e]
  apply (accessible U a _).sub_mem
  · exact subset_span ⟨i,v,by omega,rfl⟩
  exact (accessible U a _).smul_mem d (subset_span ⟨i+k,by omega,by omega,rfl⟩)

def funded (ε δ : ℝ) (R : ℕ) := ε*((1+δ)^R-1)

theorem more (ε δ : ℝ) (R : ℕ) :
    funded ε δ (R+1) = δ*ε + funded ((1+δ)*ε) δ R := by
  unfold funded
  rw [pow_succ]
  ring

theorem extract (p : 0 ≤ δ) (d : δ ≤ 1) (e : 0 ≤ ε)
    (h : hidden U a b (L*R) ε)
    (s : ‖b‖*‖a‖ * (√(1-δ^2))^R + funded ε δ R < |inner ℝ b a|) :
    ∃ x ∈ accessible U a (L*R), good U L δ x ∧ ‖x‖ ≤ ‖a‖ ∧
      |inner ℝ b a| ≤ |inner ℝ b x|+funded ε δ R := by
  induction R generalizing ε a with
  | zero =>
    simp only [funded,pow_zero,mul_one,sub_self,mul_zero,add_zero] at s
    exact False.elim ((not_le_of_gt s) (abs_real_inner_le_norm b a))
  | succ R ih =>
    rw [Nat.mul_succ] at h ⊢
    rw [more,pow_succ] at s
    by_cases g : good U L δ a
    · refine ⟨a,start _ _ _,g,le_rfl,le_add_of_nonneg_right ?_⟩
      exact mul_nonneg e (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
    obtain ⟨k,t,v,w,c,j⟩ := cut g p
    let x := trim U a k t
    have u := h.loss v w c
    have z : ‖x‖ ≤ ‖a‖*√(1-δ^2) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,sq_sqrt (by nlinarith)]
      exact j
    have r : ‖b‖*‖x‖*(√(1-δ^2))^R + funded ((1+δ)*ε) δ R < |inner ℝ b x| := by
      have l := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left z (norm_nonneg b)) (pow_nonneg (sqrt_nonneg (1-δ^2)) R)
      change _ ≤ |inner ℝ b x| + _ at u
      linarith
    obtain ⟨y,i,f,m,k'⟩ := ih (by positivity) (h.next v w c) r
    refine ⟨y,include_trim v w i,f,m.trans (z.trans ?_),?_⟩
    · exact mul_le_of_le_one_right (norm_nonneg a) ((sqrt_le_sqrt (show 1-δ^2 ≤ 1 by nlinarith)).trans_eq sqrt_one)
    rw [more]
    linarith

end ClockFlow.Arrow
