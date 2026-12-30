import ModularTime.PolicyDecision

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {m n i k : ℕ} {q : ℕ → ℕ → ℝ}


theorem weight_pos (L : m-n ≤ i) (hi : i ≤ n) : 0 < weight m n i :=
  Real.sqrt_pos.mpr (div_pos (mass_pos hi) (mass_pos (by omega)))

theorem choose_cross_strict (nm : n < m) (hi : i < n) (L : m-n ≤ i) :
    n.choose (i+1) * n.choose (m-i) < n.choose i * n.choose (m-(i+1)) := by
  let j := m-(i+1)
  have e : m-i = j+1 := by unfold j; omega
  rw [e]
  apply Nat.lt_of_mul_lt_mul_right
  calc
    _ * ((i+1)*(j+1)) = (n.choose (i+1)*(i+1)) * (n.choose (j+1)*(j+1)) := by ring
    _ = n.choose i * n.choose j * ((n-i)*(n-j)) := by
      rw [Nat.choose_succ_right_eq,Nat.choose_succ_right_eq]
      ring
    _ < n.choose i * n.choose j * ((j+1)*(i+1)) := by
      apply Nat.mul_lt_mul_of_pos_left
      · exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    _ = _ := by ring

theorem decreasing (nm : n < m) (L : m-n ≤ i) (hi : i < n) :
    weight m n (i+1) < weight m n i := by
  apply Real.sqrt_lt_sqrt (by unfold mass; positivity)
  rw [div_lt_div_iff₀ (mass_pos (by omega)) (mass_pos (by omega))]
  simp only [mass,div_mul_div_comm]
  exact div_lt_div_of_pos_right (by exact_mod_cast choose_cross_strict nm hi L) (by positivity)

theorem inverse_cost (L : m-n ≤ i) (hi : i ≤ n) :
    (weight m n i)⁻¹ ^ 2 * mass n i = mass n (m-i) := by
  have a := mass_pos hi
  have b := mass_pos (show m-i ≤ n by omega)
  rw [inv_pow,weight,Real.sq_sqrt (div_pos a b).le,inv_div,div_mul_cancel₀ _ a.ne']


end ModularTime.Horizon

