import ModularTime.AreaArcHeat

/-! The uniform tail comparison is needed even when a packet has
no characteristic frequency. Its shape enters through the first,
second and reciprocal moments of the Fourier mass. -/
noncomputable section
namespace ModularTime.Gowdy.Arc
open Finset Real
set_option maxHeartbeats 1200000

variable {I : Type*} [Fintype I]
variable {n a b c u t : ℝ}

def tailProb (h k : I → ℝ) (n : ℝ) := ∑ i, if n < k i then h i^2 else 0

def tailInv (h k : I → ℝ) (n : ℝ) := ∑ i, if n < k i then h i^2/k i else 0

theorem freq (h k : I → ℝ) (hk : ∀ i, 1 ≤ k i)
    (hp : ∑ i, h i^2 = 1) (hn : 1 ≤ n) :
    let t := tailProb h k n
    let u := tailInv h k n
    let b := moment h k
    let c := moment h (fun i => k i^2)
    0 ≤ t ∧ t ≤ 1 ∧ n*t ≤ b ∧ 0 ≤ u ∧ n^2*u ≤ b ∧ n^3*u ≤ c := by
  intro t u b c
  have hk' (i : I) := one_pos.trans_le (hk i)
  have h1 (i : I) (m : ℕ) :
      n^(m+1) * (if n < k i then h i^2/k i else 0) ≤ h i^2*(k i)^m := by
    have hi := hk' i
    split_ifs with h'
    · rw [← mul_div_assoc,div_le_iff₀ hi]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (one_pos.trans_le hn).le h'.le (m+1))
        (sq_nonneg (h i))).trans_eq (by ring)
    · rw [mul_zero]
      positivity
  refine ⟨sum_nonneg (fun i _ => by split <;> positivity),?_,?_,
    sum_nonneg (fun i _ => by have := hk' i; split <;> positivity),?_,?_⟩
  · exact (sum_le_sum (s:=univ) (fun i _ =>
      show (if n < k i then h i^2 else 0) ≤ h i^2 by split <;> simp [sq_nonneg])).trans_eq hp
  · unfold t tailProb
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hi := hk' i
    split_ifs with h'
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h'.le (sq_nonneg _)
    · rw [mul_zero]; positivity
  · unfold u tailInv
    rw [mul_sum]
    exact sum_le_sum (fun i _ => by simpa using h1 i 1)
  · unfold u tailInv
    rw [mul_sum]
    exact sum_le_sum (fun i _ => h1 i 2)

theorem small_shape (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (h1 : n^2*u ≤ b) (h2 : n^3*u ≤ c) :
    n^2 * (√(a*u))^2 ≤ a*b ∧ n^3 * (√(a*u))^2 ≤ b+a*c := by
  rw [Real.sq_sqrt (mul_nonneg ha hu)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1 ha]
  · linarith only [mul_le_mul_of_nonneg_left h2 ha,hb]

theorem broad_shape (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h2 : b ≤ c) (hc : b^2 ≤ c) (ht : 0 ≤ t) (hl : t ≤ 1) (hm : n*t ≤ b) :
    t/n ≤ 1/n ∧ n^3 * (√(a*b) * (1/n^2 + t/n))^2 ≤ 4*(b+a*c) := by
  have hp := one_pos.trans_le hn
  have h1 : n*t^2 ≤ b :=
    (mul_le_mul_of_nonneg_left (by nlinarith : t^2 ≤ t) hp.le).trans hm
  refine ⟨div_le_div_of_nonneg_right hl hp.le,?_⟩
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha hb)]
  have h3 : a*b/n ≤ a*c := (div_le_self (mul_nonneg ha hb) hn).trans
    (mul_le_mul_of_nonneg_left h2 ha)
  have h4 : a*b*(n*t^2) ≤ a*c := by
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left hc ha]
  have h5 := mul_le_mul_of_nonneg_left (sq_nonneg (1/n^2-t/n))
    (show 0 ≤ n^3*(a*b) by positivity)
  have he : n^3*(a*b*(1/n^2+t/n)^2) + n^3*(a*b)*(1/n^2-t/n)^2 =
      2*(a*b/n+a*b*(n*t^2)) := by field_simp; ring
  linarith only [h3,h4,h5,he,hb]

theorem pointer (m K R E C : ℝ) (hm : 0 < m) (hr : 1 ≤ R) (he : 0 < E)
    (hk : K^2 ≤ m) (hl : K^3 ≤ R*E) (hc : 0 ≤ C) :
    m/R*(C*(K/m)^2*(1+m*K/E)) ≤ 2*C := by
  have hp := one_pos.trans_le hr
  have h : K^2 ≤ m*R := hk.trans (le_mul_of_one_le_right hm.le hr)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hc he.le),
    mul_le_mul_of_nonneg_right hl (mul_nonneg hc hm.le)]

end ModularTime.Gowdy.Arc
