import ClockFlow.WaveSize

/-! All translated pulse supports are disjoint, including copies
across the boundary of a unit interval. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

variable (g : Ratio a) (s : Scale N t)
include g s

theorem apart (p : i < j) (d : |i| ≤ (N:ℤ)) (q : |j| ≤ (N:ℤ)) :
    2*(N*t) < |site a j n-site a i m| := by
  by_contra! e
  let k := (j-i).toNat
  have v : (k:ℝ) = (j:ℝ)-i := by exact_mod_cast (show (k:ℤ) = j-i by omega)
  have w : 0 < k := by unfold k; omega
  have z : (k:ℝ) ≤ 2*N := by
    rw [abs_le] at d q
    exact_mod_cast (show k ≤ 2*N by unfold k; omega)
  have r : |(k:ℝ)*a-((m:ℝ)-n)| ≤ 2*(N*t) := by
    rw [v,show ((j:ℝ)-i)*a-(m-n) = site a j n-site a i m by unfold site; ring]
    exact e
  have o := abs_le.mp r
  have l : 1 ≤ (k:ℝ) := by exact_mod_cast w
  have j1 : (n:ℝ) ≤ m := by nlinarith [s.radius,g.lower]
  let b := (m-n).toNat
  have b1 : (b:ℝ) = (m:ℝ)-n := by
    have c : n ≤ m := by exact_mod_cast j1
    exact_mod_cast (show (b:ℤ) = m-n by unfold b; omega)
  have b2 : (b:ℝ) ≤ 5*N := by
    rw [b1]
    nlinarith [g.upper,s.large,s.radius]
  have c := g.gap (show 0 < k+b by omega) (show b ≤ k+b by omega)
  rw [Nat.cast_add,show ((k:ℝ)+b)*a-b*(a+1) = k*a-(m-n) by rw [b1]; ring] at c
  have ub := mul_le_mul (show (k:ℝ)+b ≤ 7*N by linarith) r (abs_nonneg _) (by positivity)
  linarith [s.exactSize]

theorem separate (d : |i| ≤ (N:ℤ)) (q : |j| ≤ (N:ℤ))
    (b : |site a j n-site a i m| ≤ 2*(N*t)) : i = j ∧ m = n := by
  rcases lt_trichotomy i j with p|p|p
  · exact (b.not_gt (apart g s p d q)).elim
  · subst j
    refine ⟨rfl,?_⟩
    rw [site,site,add_sub_add_left_eq_sub] at b
    have v : |(n:ℝ)-m| < 1 := by linarith [s.radius]
    have h : |n-m| < 1 := by exact_mod_cast v
    rw [abs_lt] at h
    omega
  · rw [abs_sub_comm] at b
    exact (b.not_gt (apart g s p q d)).elim

end ClockFlow.Golden.Waves
