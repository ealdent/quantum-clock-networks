import ClockFlow.AngularTest
import ClockFlow.ShortClock

/-! In the high-contrast regime the original readings themselves are
almost orthogonal. The estimate applies to every lag simultaneously. -/
noncomputable section
namespace ClockFlow.FiniteSignal
open Real Finset Arrow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : E ≃ₗᵢ[ℝ] E} {a b : E} {j k m : ℕ} {t : ℝ}

variable {N : ℕ}

def loss (V : E ≃ₗᵢ[ℝ] E) (a b : E) (N : ℕ) :=
  2 - (inward N+1)*delta V a b 0 + guard V a b N

def allowance (V : E ≃ₗᵢ[ℝ] E) (a b : E) (N : ℕ) :=
  let d := loss V a b N
  |1-delta V a b 0| + d + guard V a b N + √(2*d)

theorem close (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1) (N : ℕ) (V : E ≃ₗᵢ[ℝ] E) :
    |inner ℝ b a-1| ≤ loss V a b N ∧ ‖a-b‖ ≤ √(2*loss V a b N) := by
  have e := side V a b N
  have f := (mul_le_of_le_one_left (norm_nonneg a) v).trans u
  have h := (le_abs_self _).trans ((abs_real_inner_le_norm b a).trans f)
  have d : 1-inner ℝ b a ≤ loss V a b N := by unfold loss; linarith
  refine ⟨?_,le_sqrt_of_sq_le ?_⟩
  · rw [abs_of_nonpos (by linarith : inner ℝ b a-1 ≤ 0)]
    linarith
  rw [norm_sub_sq_real,real_inner_comm]
  nlinarith [norm_nonneg a,norm_nonneg b]

theorem past (h : j ≤ N) (V : E ≃ₗᵢ[ℝ] E) (a b : E) :
    |inner ℝ b (V a)-inner ℝ b (tick V (↑(j+1:ℕ)) a)| ≤ guard V a b N := by
  let f := fun k : ℕ => inner ℝ b (tick V (↑(k+1:ℕ)) a)
  have u : f 0 = inner ℝ b (V a) := by simp [f,tick]
  have t (k : ℕ) : f k - f (k+1) = 1*delta V a b (k+1) := by
    unfold f
    rw [delta,one_mul,Nat.cast_succ (k+1),join,tick,tick,tick,tick,zpow_one,map_sub,
      inner_sub_right]
  change |inner ℝ b (V a)-f j| ≤ _
  rw [← u,← sum_range_sub' f]
  simp_rw [t]
  apply abs_le_sqrt
  refine (sum_mul_sq_le_sq_mul_sq (range j) (fun _ => 1) _).trans ?_
  apply mul_le_mul _ _ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
    linarith [show (j:ℝ) ≤ N by exact_mod_cast h]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => sq_nonneg _

theorem return_bound (h : j ≤ N) (V : E ≃ₗᵢ[ℝ] E) (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1) :
    |inner ℝ a (tick V (↑(j+1:ℕ)) a)| ≤ allowance V a b N ∧
    |inner ℝ b (tick V (↑(j+1:ℕ)) b)| ≤ allowance V a b N := by
  obtain ⟨g,l⟩ := close u v N V
  have e := past h V a b
  have d : delta V a b 0 = inner ℝ b a-inner ℝ b (V a) := by
    rw [delta,Nat.cast_zero,origin,inner_sub_right]
  have m : |inner ℝ b (tick V (↑(j+1:ℕ)) a)| ≤
      |1-delta V a b 0|+loss V a b N+guard V a b N := by
    exact abs_le.mpr ⟨by linarith [(abs_le.mp g).1,(abs_le.mp e).2,neg_le_abs (1-delta V a b 0)],
      by linarith [(abs_le.mp g).2,(abs_le.mp e).1,le_abs_self (1-delta V a b 0)]⟩
  let i := (↑(j+1:ℕ):ℤ)
  have r := abs_real_inner_le_norm (a-b) (tick V i a)
  rw [inner_sub_left,fixed_norm] at r
  have s := abs_real_inner_le_norm b (tick V i (a-b))
  have q : tick V i (a-b)=tick V i a-tick V i b := map_sub _ _ _
  rw [fixed_norm,q,inner_sub_right] at s
  have c := r.trans ((mul_le_of_le_one_right (norm_nonneg _) u).trans l)
  have y := s.trans ((mul_le_of_le_one_left (norm_nonneg _) v).trans l)
  unfold i at c y
  unfold allowance
  constructor <;> exact abs_le.mpr ⟨by linarith [(abs_le.mp m).1,(abs_le.mp c).1,(abs_le.mp y).2],by linarith [(abs_le.mp m).2,(abs_le.mp c).2,(abs_le.mp y).1]⟩

end ClockFlow.FiniteSignal
