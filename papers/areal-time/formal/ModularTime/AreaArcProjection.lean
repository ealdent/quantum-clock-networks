import ModularTime.AreaArcRows
import ModularTime.AreaSharpScore

/-! Sum of randomly assigned packet transitions on a correlated
physical input. Inter-copy terms depend only on the mean projected
transitions. Products of quantum input states are not assumed. -/
noncomputable section
namespace ModularTime.Gowdy.Arc
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1400000

variable {I H Ω : Type*} [Fintype I] [Fintype Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem average_pair (p q : Ω → ℝ) (f g : Ω → H) :
    ∑ x, ∑ y, p x*q y*⟪f x,g y⟫_ℝ = ⟪∑ x, p x • f x,∑ y, q y • g y⟫_ℝ := by
  rw [sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm (q _) (p _)]

theorem projection (p : Ω → ℝ) (x : I → Ω → H) (y : I → H)
    (h : ∀ i j, i ≠ j → (∑ s, p s * ⟪x i s, x j s⟫_ℝ) = ⟪y i,y j⟫_ℝ) :
    (∑ s, p s*‖∑ i, x i s‖^2) ≤ ‖∑ i, y i‖^2 + ∑ i, ∑ s, p s*‖x i s‖^2 := by
  classical
  have hx : (∑ s, p s*‖∑ i, x i s‖^2) =
      ∑ i, ∑ j, ∑ s, p s*⟪x i s,x j s⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq,sum_inner]
    simp only [inner_sum,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_comm)
  rw [hx,← real_inner_self_eq_norm_sq,sum_inner,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [inner_sum]
  have hh : (∑ s, p s*‖x i s‖^2) =
      ∑ j : I, if i=j then (∑ s, p s*‖x i s‖^2) else 0 := by simp
  rw [hh,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split_ifs with hij
  · subst j
    simp only [real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [h i j hij,add_zero]

omit [InnerProductSpace ℝ H] in
theorem commute_bound (z : I → H) (u : I → ℝ) {d : ℝ}
    (h : ∀ i, ‖z i‖^2 ≤ d^2*u i) :
    ‖∑ i, z i‖^2 ≤ (Fintype.card I:ℝ)*d^2*(∑ i, u i) := by
  have hu := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ‖z i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hu
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [← mul_sum] at hh
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ z) 2).trans
  exact hu.trans ((mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ (Fintype.card I:ℝ))).trans_eq (mul_assoc _ _ _).symm)

theorem via_cut (L T X P : H) (Q : H →ₗ[ℝ] H) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)
    {z S b : ℝ} (hS : 0 < S) (hTail : S*‖P‖^2 ≤ b)
    (hT : ‖T‖^2 ≤ 3*S*b) (hZ : |z| ≤ ‖X+T‖ + S*‖P‖) :
    |z| ≤ ‖L‖+‖X-Q L‖ + (1+√3)*√(S*b) := by
  have hh : ‖X‖ ≤ ‖L‖+‖X-Q L‖ := by
    have he := norm_add_le (Q L) (X-Q L)
    rw [add_sub_cancel] at he
    exact he.trans (add_le_add (hQ _) le_rfl)
  have h1 : S*‖P‖ ≤ √(S*b) :=
    le_sqrt_of_sq_le (by linarith only [mul_le_mul_of_nonneg_left hTail hS.le])
  have h2 : ‖T‖ ≤ √3*√(S*b) := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (3:ℝ))]
    exact le_sqrt_of_sq_le (by linarith only [hT])
  linarith only [hZ,hh,h1,h2,norm_add_le X T]

end ModularTime.Gowdy.Arc
