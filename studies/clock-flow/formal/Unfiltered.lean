import ClockFlow.DirectRead

/-! Convert the finite alignment calculation back to the two probes
in the original mean-commutator experiment. -/
noncomputable section
namespace ClockFlow.FiniteSignal
open Real Finset Arrow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : E ≃ₗᵢ[ℝ] E} {a b : E} {j k m : ℕ} {t : ℝ}

def error (P : Polar E) (a b : E) (N : ℕ) :=
  let r := 2*P.probe a b (-1)
  let g := √(((N:ℝ)+1) * (4*reverseError P a b N))
  let d := 2 - (inward N+1)*r + g
  |1-r| + d + g + √(2*d)

theorem phase_cancel (P : Polar E) (a b : E) (k : ℕ) :
    |inner ℝ (P.tune b) (tick (step P.U) k (P.tune a))| =
    |inner ℝ b (tick P.U k a)| := by
  have h (x : E) : P.U (P.tune x) = P.tune (P.U x) := by
    rw [Polar.tune,Polar.tune,P.operator x,P.operator (P.phase x),map_neg,map_neg,map_neg]
  have i : tick P.U k (P.tune a) = P.tune (tick P.U k a) := by
    induction k with
    | zero => rw [Nat.cast_zero,origin,origin]
    | succ k ih => rw [Nat.cast_succ,P.translated,P.translated,ih,h]
  rw [tick_step,i,real_inner_smul_right,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,Polar.tune,Polar.tune,P.U.inner_map_map,P.phase.inner_map_map]

theorem original (P : Polar E) (N : ℕ) (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1) (r : j ≤ N) :
    |inner ℝ a (tick P.U (↑(j+1:ℕ)) a)| ≤ error P a b N ∧
    |inner ℝ b (tick P.U (↑(j+1:ℕ)) b)| ≤ error P a b N := by
  have w : ‖P.tune b‖ ≤ 1 := (P.tune_norm b).le.trans v
  obtain ⟨g,d⟩ := return_bound r (step P.U) u w
  have f : allowance (step P.U) a (P.tune b) N = error P a b N := by
    simp only [allowance,error,loss,guard,guard_probe,first]
  rw [phase_cancel,f] at d
  rw [tick_step,real_inner_smul_right,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,f] at g
  exact ⟨g,d⟩

theorem finite_bound (P : Polar E) (N : ℕ) (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1)
    (h : ∀ k : ℕ, k < N → P.probe a b k = 0) :
    |P.probe a b (-1)| ≤ 1/(2*price N) := by
  have e : reverseError P a b N = 0 := by
    apply sum_eq_zero
    intro i r
    rw [h i (mem_range.mp r),zero_pow (by decide)]
  have d := robust P a b N
  rw [e,mul_zero,sqrt_zero,add_zero] at d
  apply (le_div_iff₀ (mul_pos two_pos (price_pos _))).mpr
  linarith [(mul_le_of_le_one_left (norm_nonneg _) v).trans u]

theorem endpoint (P : Polar E) (N : ℕ) (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1)
    (h : ∀ k : ℕ, k < N → P.probe a b k = 0) (e : P.probe a b (-1) = 1/(2*price N)) :
    let V := step P.U
    P.tune b = X V a (tilt N) (N+1) ∧ Y V a (tilt N) (N+1) = 0 := by
  let V := step P.U
  let t := tilt N
  have q : inner ℝ (P.tune b) (X V a t (N+1)) = 1 := by
    unfold V t
    rw [main_row,first,e]
    have z (k : ℕ) (p : k ∈ range N) : delta (step P.U) a (P.tune b) (k+1) = 0 := by
      rw [returned,h k (mem_range.mp p),mul_zero,mul_zero]
    rw [sum_eq_zero (fun k r => by rw [z k r,mul_zero]),zero_add]
    change price N * _ = _
    have p := price_pos N
    field_simp
  have w := norm_sub_sq_real (P.tune b) (X V a t (N+1))
  rw [q,P.tune_norm] at w
  have d : ‖P.tune b-X V a t (N+1)‖^2 + ‖Y V a t (N+1)‖^2 ≤ 0 := by
    nlinarith [energy V a t (N+1),norm_nonneg a,norm_nonneg b]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖Y V a t (N+1)‖])),
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P.tune b-X V a t (N+1)‖])⟩

end ClockFlow.FiniteSignal
