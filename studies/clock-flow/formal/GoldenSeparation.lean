import ClockFlow.Golden

/-! A direct descent proves a uniform separation for orbit samples.
We will need it even when the recovered calibration has steep segments. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

theorem descent (n : ℕ) : 0 < n → ∀ m : ℕ, n^2 ≠ n*m + m^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k m p
    have mpos : 0 < m := by
      by_contra! h
      have := Nat.eq_zero_of_le_zero h
      subst m
      nlinarith
    have ms : m < n := by
      by_contra! h
      nlinarith
    apply ih m ms mpos (n-m)
    have t : ((n:ℤ))^2 = n*m+(m:ℤ)^2 := by exact_mod_cast p
    have e : (m:ℤ)^2 = m*((n-m:ℕ):ℤ)+((n-m:ℕ):ℤ)^2 := by
      rw [Nat.cast_sub ms.le]
      linarith
    exact_mod_cast e

theorem Ratio.gap (g : Ratio a) {m : ℕ} (k : 0 < n) (l : m ≤ n) :
    1 ≤ n * |n*a-m*(a+1)| := by
  have h : 1 ≤ |(n:ℤ)^2-(n:ℤ)*m-(m:ℤ)^2| := by
    have d : (n:ℤ)^2 ≠ n*m+(m:ℤ)^2 := by exact_mod_cast descent n k m
    have t : 0 < |(n:ℤ)^2-(n:ℤ)*m-(m:ℤ)^2| := abs_pos.mpr (by omega)
    omega
  have e : (1:ℝ) ≤ |(n:ℝ)^2-n*m-(m:ℝ)^2| := by exact_mod_cast h
  let z := n*(a-1)+m*(2-a)
  have p : 0 ≤ z := by
    unfold z
    have := g.lower
    have := g.upper
    exact add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by positivity) (by linarith))
  have q : z ≤ n := by
    unfold z
    have t : (m:ℝ) ≤ n := by exact_mod_cast l
    nlinarith [g.upper]
  have eq : z*(n*a-m*(a+1)) = (n:ℝ)^2-n*m-(m:ℝ)^2 := by
    unfold z
    linear_combination ((n:ℝ)-m)^2*g.sq
  rw [← eq,abs_mul,abs_of_nonneg p] at e
  exact e.trans (mul_le_mul_of_nonneg_right q (abs_nonneg _))

theorem Ratio.spread (g : Ratio a) (x : ℝ) (k : j < n) :
    1 ≤ (n:ℝ)*|walk a n x-walk a j x| := by
  obtain ⟨m,t,h⟩ := net_shift a (walk a j x) (n-j)
  rw [← concat,Nat.sub_add_cancel (Nat.le_of_lt k)] at h
  rw [h,show walk a j x+(n-j:ℕ)*a-m*(a+1)-walk a j x =
      (n-j:ℕ)*a-m*(a+1) by ring]
  exact (g.gap (by omega : 0 < n-j) t).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n j) (abs_nonneg _))

end ClockFlow.Golden
