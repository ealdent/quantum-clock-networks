import ClockFlow.Companion

/-! Deterministic error over a finite set of reverse probes. -/
noncomputable section
namespace ClockFlow.FiniteSignal
open Real Finset Arrow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : E ≃ₗᵢ[ℝ] E} {a b : E} {j k m : ℕ} {t : ℝ}

def price (N : ℕ) := cos (tilt N)^(N+2)
def margin (N : ℕ) := ((N:ℝ)+1)/4 - price N ^ 2
def weights (N k : ℕ) := (line (tilt N) (N+1) (k+1)).1

theorem price_pos (N : ℕ) : 0 < price N := pow_pos (tilt_cos N) _

theorem retained (N : ℕ) :
    ((N:ℝ)+1)/4 ≤ ∑ k ∈ range (N+1), (line (tilt N) (N+1) k).2^2 := by
  have s := sum_mul_sq_le_sq_mul_sq (range (N+1)) (fun _ => (1:ℝ))
    (fun k => (line (tilt N) (N+1) k).2)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_succ] at s
  have y := (masses_formula (tilt N) (N+1)).2
  rw [phase_end,Nat.cast_succ,sin_pi_div_two,mul_one] at y
  unfold massY at y
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<N+1)
  refine le_trans (le_of_eq ?_) s
  rw [show (N:ℝ)+1 = -2*(∑ k ∈ range (N+1), (line (tilt N) (N+1) k).2) by linarith]
  ring

theorem weight_bound (N : ℕ) : ∑ k ∈ range N, weights N k^2 ≤ margin N := by
  have h := budget (tilt N) (N+1)
  rw [expense,sum_add_distrib,sum_range_succ' (fun k => (line (tilt N) (N+1) k).1^2),
    initial,tuned,sub_zero] at h
  unfold weights margin price
  linarith [retained N]

def reverseError (P : Polar E) (a b : E) (N : ℕ) :=
  ∑ k ∈ range N, (P.probe a b k)^2

theorem robust (P : Polar E) (a b : E) (N : ℕ) :
    price N * |P.probe a b (-1)| ≤ ‖b‖*‖a‖/2 +
      √(margin N * reverseError P a b N) := by
  let V := step P.U
  let d := P.tune b
  let r := fun k : ℕ => (-1:ℝ)^(k+1) * P.probe a b k
  let S := ∑ k ∈ range N, weights N k * r k
  have h := main_row V a d N
  have l : inner ℝ d (X V a (tilt N) (N+1)) =
      2*S + 2 * (price N * P.probe a b (-1)) := by
    rw [h,show delta V a d 0 = _ from first P a b,price,show S=∑ k ∈ range N, weights N k * r k from rfl,Finset.mul_sum]
    congr 1
    · apply sum_congr rfl
      intro k _
      unfold V d weights r
      rw [returned]
      ring
    ring
  have e : |inner ℝ d (X V a (tilt N) (N+1))| ≤ ‖b‖ * ‖a‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [show ‖d‖=‖b‖ from P.tune_norm b]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (energy V a (tilt N) (N+1)).le
  have f : |S| ≤ √(margin N * reverseError P a b N) := by
    apply abs_le_sqrt
    refine (sum_mul_sq_le_sq_mul_sq (range N) (weights N) r).trans ?_
    have g : ∑ k ∈ range N, r k ^ 2 = reverseError P a b N := by
      apply sum_congr rfl
      intro k _
      unfold r
      rw [mul_pow,← pow_mul,mul_comm (k+1),pow_mul]
      norm_num
    rw [g]
    exact mul_le_mul_of_nonneg_right (weight_bound N) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [l] at e
  rw [← abs_of_pos (price_pos N),← abs_mul]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1,(abs_le.mp f).2],
    by linarith [(abs_le.mp e).2,(abs_le.mp f).1]⟩

end ClockFlow.FiniteSignal
