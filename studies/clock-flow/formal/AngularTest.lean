import ClockFlow.ReturnError

/-! The full one-parameter family of rotations estimates the
relative alignment of the original probes as well as the signal. -/
noncomputable section
namespace ClockFlow.FiniteSignal
open Real Finset Arrow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : E ≃ₗᵢ[ℝ] E} {a b : E} {j k m : ℕ} {t : ℝ}

def extra (V : E ≃ₗᵢ[ℝ] E) (a b : E) (N : ℕ) :=
  ∑ k ∈ range N, (delta V a b (k+1))^2

def guard (V : E ≃ₗᵢ[ℝ] E) (a b : E) (N : ℕ) :=
  √(((N:ℝ)+1)*extra V a b N)

theorem nonnegative (V : E ≃ₗᵢ[ℝ] E) (a b : E) (N : ℕ) : 0 ≤ extra V a b N :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem guard_probe (P : Polar E) (a b : E) (N : ℕ) :
    extra (step P.U) a (P.tune b) N = 4*reverseError P a b N := by
  rw [extra,reverseError,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [returned,mul_pow,← pow_mul,mul_comm (i+1),pow_mul]
  norm_num
  ring

theorem angular (V : E ≃ₗᵢ[ℝ] E) (a b : E) (N : ℕ) (t : ℝ) :
    |cos t^(N+2)*delta V a b 0 + cos (angles t (N+1))*(inner ℝ b a-delta V a b 0)| ≤
      ‖b‖ * ‖a‖ + guard V a b N := by
  let f := fun k => (line t (N+1) (k+1)).1
  let g := fun k => delta V a b (k+1)
  have e : |inner ℝ b (X V a t (N+1))| ≤ ‖b‖ * ‖a‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (energy V a t (N+1)).le
  have d : inner ℝ b (X V a t (N+1)) =
      (cos t^(N+2)*delta V a b 0 + cos (angles t (N+1))*(inner ℝ b a-delta V a b 0)) +
        ∑ k ∈ range N, f k*g k := by
    unfold X applyRow
    rw [inner_add_right,inner_sum,sum_range_succ']
    simp only [real_inner_smul_right,initial,f,g,delta]
    ring
  have v : |∑ k ∈ range N, f k*g k| ≤ guard V a b N := by
    apply abs_le_sqrt
    refine (sum_mul_sq_le_sq_mul_sq (range N) f g).trans ?_
    apply mul_le_mul_of_nonneg_right _ (nonnegative V a b N)
    have p := funds t (N+1)
    rw [sum_range_succ',Nat.cast_succ] at p
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) p
  rw [d] at e
  exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1,(abs_le.mp v).2],
    by linarith [(abs_le.mp e).2,(abs_le.mp v).1]⟩

def inward (N : ℕ) := cos (2*tilt N)^(N+2)

theorem side (V : E ≃ₗᵢ[ℝ] E) (a b : E) (N : ℕ) :
    (inward N+1)*delta V a b 0 - ‖b‖*‖a‖ - guard V a b N ≤ inner ℝ b a := by
  have e := (abs_le.mp (angular V a b N (2*tilt N))).2
  have f : angles (2*tilt N) (N+1) = π := by
    have q := phase_end N
    unfold angles at *
    linarith
  rw [f,cos_pi] at e
  unfold inward
  linarith

end ClockFlow.FiniteSignal
