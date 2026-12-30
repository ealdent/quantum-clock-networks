import ModularTime.WeightPrefix

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {m n i k : ℕ} {q : ℕ → ℕ → ℝ}


def limit (m n : ℕ) :=
  if m ≤ n then 1 else ∑ i ∈ Icc (m-n) n, geometric m n i

def loss (m n : ℕ) (q : ℕ → ℕ → ℝ) (i : ℕ) :=
  (geometric m n i - rowsum n q i)^2 / geometric m n i

theorem loss_pos (m n : ℕ) (q : ℕ → ℕ → ℝ) (i : ℕ) : 0 ≤ loss m n q i :=
  div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem loss_eq (L : m-n ≤ i) (hi : i ≤ n) (q : ℕ → ℕ → ℝ) :
    loss m n q i = geometric m n i +
      weight m n i * ((rowsum n q i)^2 / mass n i) - 2 * rowsum n q i := by
  rw [weighted_eq L hi]
  have p := geometric_pos L hi
  unfold loss
  field_simp
  ring

/-- A stability estimate for every allowable comparison matrix, with
no dimension parameter. The discrepancy term controls each row separately. -/
theorem Band.deficit (h : Band m n q) (nm : n < m) :
    ∑ i ∈ Icc (m-n) n, loss m n q i ≤ 2 * (limit m n - total n q) := by
  rw [limit,if_neg (by omega),h.total_eq]
  by_cases L : m-n ≤ n
  · rw [sum_congr rfl (fun i hi => loss_eq (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 q),
      sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
    linarith [h.weighted nm.le L]
  simp [Icc_eq_empty_of_lt (not_le.mp L)]

theorem Band.upper (h : Band m n q) : total n q ≤ limit m n := by
  by_cases v : m ≤ n
  · rw [limit,if_pos v]
    exact h.unit
  have a : 0 ≤ 2 * (limit m n - total n q) :=
    (sum_nonneg fun _ _ => loss_pos _ _ _ _).trans (h.deficit (not_le.mp v))
  linarith

theorem delay (d : 2*n < m) : limit m n = 0 := by
  rw [limit,if_neg (by omega)]
  simp [Icc_eq_empty_of_lt (show n < m-n by omega)]

theorem first_visible (v : 0 < n) : limit (2*n) n = 1 / (2:ℝ)^n := by
  rw [limit,if_neg (by omega)]
  have h : 2*n-n = n := by omega
  simp only [h,Icc_self,sum_singleton,geometric,mass,Nat.choose_self,Nat.cast_one]
  exact Real.sqrt_mul_self (by positivity)


end ModularTime.Horizon

