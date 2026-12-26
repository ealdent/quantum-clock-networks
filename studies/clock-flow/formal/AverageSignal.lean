import ClockFlow.PriceOfWords

/-! Average bound for an arbitrary finite local readout. The reference
output distribution need not agree with the ensemble mean. -/
noncomputable section
namespace ClockFlow.Signal
open Real Set Finset
variable {p q r u v a b C L G H : ℝ}

variable {D J : Type*} [Fintype D] [Fintype J]
    {A B : J → ℝ} {P : D → J → ℝ} {m : D → ℝ} {e : D → ℝ}

def diff (A B : J → ℝ) := ∑ i, A i*(log (A i)-log (B i))

theorem positive (a : ∀ i, 0 < A i) (b : ∀ i, 0 < B i)
    (h : ∑ i, A i = 1) (k : ∑ i, B i = 1) :
    0 ≤ diff A B := by
  have t (i : J) : A i-B i ≤ A i*(log (A i)-log (B i)) := by
    have w := log_le_sub_one_of_pos (div_pos (b i) (a i))
    rw [log_div (b i).ne' (a i).ne'] at w
    have u := mul_le_mul_of_nonneg_left w (a i).le
    rw [mul_sub _ (B i/A i),mul_div_cancel₀ _ (a i).ne'] at u
    linarith
  have c := sum_le_sum (s := univ) (fun i _ => t i)
  rwa [sum_sub_distrib,h,k,sub_self] at c

theorem reference (h : ∀ i, A i = ∑ j, m j * P j i) (B : J → ℝ) :
    ∑ j, m j*diff (P j) B = (∑ j, m j*diff (P j) A)+diff A B := by
  unfold diff
  simp only [mul_sum]
  rw [sum_comm, sum_comm (f := fun j i => m j * (P j i * (log (P j i)-log (A i)))),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h i,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem ceiling (a : ∀ i, 0 < A i) (b : ∀ i, 0 < B i)
    (h : ∑ i, A i = 1) (k : ∑ i, B i = 1)
    (j : ∀ i, A i = ∑ d, m d * P d i) (g : ∀ d, 0 ≤ m d)
    (cost : ∀ d, diff (P d) B ≤ e d) :
    ∑ d, m d * diff (P d) A ≤ ∑ d, m d * e d := by
  have t := sum_le_sum (s := univ) (fun d _ => mul_le_mul_of_nonneg_left (cost d) (g d))
  rw [reference j] at t
  linarith [positive a b h k]

end ClockFlow.Signal
