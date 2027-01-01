import ModularTime.AreaOccupation

/-! Finite row and column estimates for mode mixing. In a creation
column, lowering the same pair gives its squared coefficient. Every
other compatible pair is charged against an occupied frequency. -/
noncomputable section
namespace ModularTime.Gowdy.Arc
open Finset Real
set_option maxHeartbeats 1100000

variable {I L H : Type*} [Fintype I] [Fintype L] [NormedAddCommGroup H]
variable {d A C : ℝ}

def rows (a : I → L → ℝ) (i : I) := ∑ j, a i j

theorem weighted (a : I → L → ℝ) (Z : I → L → H) (x b : L → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hZ : ∀ i j, ‖Z i j‖ ≤ a i j * (d*x j))
    (hb : ∀ j, ∑ i, rows a i * a i j ≤ b j) :
    (∑ i, ‖∑ j, Z i j‖^2) ≤ d^2 * ∑ j, b j*(x j)^2 := by
  have h1 (i : I) : ‖∑ j, Z i j‖^2 ≤
      ∑ j, (rows a i*a i j)*(d*x j)^2 := by
    have h := (norm_sum_le univ (Z i)).trans (sum_le_sum (fun j _ => hZ i j))
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    apply (Meter.row_bound (a i) (fun j => d*x j) (ha i)).trans_eq
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => mul_assoc _ _ _ |>.symm)
  apply (sum_le_sum (s:=univ) (fun i _ => h1 i)).trans
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hb j) (sq_nonneg (d*x j))).trans_eq (by ring)

theorem creation (a : I → L → ℝ) (Z : I → L → H) (x b : L → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hZ : ∀ i j, ‖Z i j‖ ≤ a i j * (d*x j))
    (hb : ∀ j, 0 ≤ b j) (hr : ∀ i j, a i j ≠ 0 → rows a i ≤ a i j+b j)
    (hc : ∀ j, (∑ i, a i j) ≤ A) (hs : ∀ j, (∑ i, (a i j)^2) ≤ C)
    (hx : ∑ j, (x j)^2 = 1) :
    (∑ i, ‖∑ j, Z i j‖^2) ≤ d^2*(C + A*∑ j, b j*(x j)^2) := by
  have h (j : L) : ∑ i, rows a i*a i j ≤ C + A*b j := by
    calc
      _ ≤ ∑ i, (a i j^2+a i j*b j) := by
        apply sum_le_sum
        intro i _
        by_cases he : a i j = 0
        · simp [he]
        linarith only [mul_le_mul_of_nonneg_right (hr i j he) (ha i j)]
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul]
        exact add_le_add (hs j) (mul_le_mul_of_nonneg_right (hc j) (hb j))
  apply (weighted a Z x (fun j => C + A*b j) ha hZ h).trans_eq
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,hx,mul_one]

theorem excited (a : I → L → ℝ) (Z : I → L → H) (x b : L → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hZ : ∀ i j, ‖Z i j‖ ≤ a i j * (d*x j))
    (hA : 0 ≤ A) (hr : ∀ i j, a i j ≠ 0 → rows a i ≤ A)
    (hc : ∀ j, (∑ i, a i j) ≤ b j) :
    (∑ i, ‖∑ j, Z i j‖^2) ≤ d^2*(A*∑ j, b j*(x j)^2) := by
  have h (j : L) : ∑ i, rows a i*a i j ≤ A*b j := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hc j) hA)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases he : a i j = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_right (hr i j he) (ha i j)
  apply (weighted a Z x (fun j => A*b j) ha hZ h).trans_eq
  simp only [mul_assoc,← mul_sum]

theorem entry_charge (a : I → ℝ) (b : I → L → ℝ) (p : L → ℝ)
    (f : I) (hb : ∀ i j, 0 ≤ b i j) (hp : ∀ j, 0 ≤ p j)
    (he : ∀ i, i ≠ f → a i ≠ 0 → ∃ j, 1 ≤ p j ∧ a i ≤ b i j) :
    (∑ i, a i) ≤ a f + ∑ j, (∑ i, b i j)*p j := by
  classical
  have h (i : I) : a i ≤ (if i = f then a f else 0)+∑ j, b i j*p j := by
    have h0 := sum_nonneg (s:=univ) (fun j _ => mul_nonneg (hb i j) (hp j))
    split_ifs with h
    · rw [h]
      exact le_add_of_nonneg_right (by simpa [h] using h0)
    rw [zero_add]
    by_cases hz : a i = 0
    · rw [hz]; exact h0
    obtain ⟨j,h1,h2⟩ := he i h hz
    exact (h2.trans (le_mul_of_one_le_right (hb i j) h1)).trans (single_le_sum
      (f:=fun j => b i j*p j) (s:=univ) (fun j _ => mul_nonneg (hb i j) (hp j)) (mem_univ j))
  apply (sum_le_sum (s:=univ) (fun i _ => h i)).trans_eq
  simp only [sum_add_distrib,Fintype.sum_ite_eq',sum_mul]
  rw [sum_comm]

end ModularTime.Gowdy.Arc
