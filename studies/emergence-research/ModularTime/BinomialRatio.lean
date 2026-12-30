import ModularTime.ScoreMatrix

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {m n i k : ℕ} {q : ℕ → ℕ → ℝ}


theorem mass_pos (h : i ≤ n) : 0 < mass n i :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos h)) (by positivity)

theorem mass_sum (n : ℕ) : ∑ i ∈ range (n+1), mass n i = 1 := by
  simp only [mass,← sum_div,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  exact div_self (by positivity)

theorem Band.unit (h : Band m n q) : total n q ≤ 1 := by
  have u := h.contract (range (n+1)) (range (n+1)) (fun _ => 1) (fun _ => 1)
  simp only [cost,one_pow,one_mul,mass_sum] at u
  unfold total
  linarith

def geometric (m n i : ℕ) := Real.sqrt (mass n i * mass n (m-i))
def weight (m n i : ℕ) := Real.sqrt (mass n i / mass n (m-i))

theorem choose_cross (nm : n ≤ m) (hi : i < n) (L : m-n ≤ i) :
    n.choose (i+1) * n.choose (m-i) ≤ n.choose i * n.choose (m-(i+1)) := by
  let j := m-(i+1)
  have e : m-i = j+1 := by unfold j; omega
  rw [e]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*(j+1) by positivity)
  calc
    _ = (n.choose (i+1)*(i+1)) * (n.choose (j+1)*(j+1)) := by ring
    _ = n.choose i * n.choose j * ((n-i)*(n-j)) := by
      rw [Nat.choose_succ_right_eq,Nat.choose_succ_right_eq]
      ring
    _ ≤ n.choose i * n.choose j * ((j+1)*(i+1)) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem falling (nm : n ≤ m) (L : m-n ≤ i) (hi : i < n) :
    weight m n (i+1) ≤ weight m n i := by
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (mass_pos (by omega)) (mass_pos (by omega))]
  simp only [mass,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast choose_cross nm hi L) (by positivity)

theorem product_weight (L : m-n ≤ i) (hi : i ≤ n) :
    weight m n i * mass n (m-i) = geometric m n i := by
  have a := mass_pos hi
  have b := mass_pos (show m-i ≤ n by omega)
  unfold weight geometric
  rw [Real.sqrt_div a.le,Real.sqrt_mul a.le,div_mul_eq_mul_div,mul_div_assoc,Real.div_sqrt]


end ModularTime.Horizon

