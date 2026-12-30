import ModularTime.Centering

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}

def copies (J : H → H → K) :=
  ∀ x y u v, ⟪J x y,J u v⟫_ℂ = ⟪x,u⟫_ℂ * ⟪y,v⟫_ℂ

theorem copies.swap (h : copies J) : copies (fun x y => J y x) := by
  intro x y u v
  rw [h,mul_comm]

theorem copies.simple (h : copies J) (u v : H) : ‖J u v‖^2 = ‖u‖^2*‖v‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← square_ip,← square_ip,← square_ip]
  exact h _ _ _ _

theorem orth_norm {u v : K} (h : ⟪u,v⟫_ℂ = 0) :
    ‖u-v‖^2 = ‖u‖^2+‖v‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← square_ip,← square_ip,← square_ip,inner_sub_left,inner_sub_right,inner_sub_right,h,
    flip h]
  ring

theorem copies.norm_pair (h : copies J) {x y : H} (a : ⟪x,y⟫_ℂ = 0)
    (M : H →L[ℂ] H) :
    ‖J (M y) x-J (M x) y‖^2 ≤ 2*‖M‖^2*‖x‖^2*‖y‖^2 := by
  have e : ⟪J (M y) x,J (M x) y⟫_ℂ = 0 := by rw [h,a,mul_zero]
  rw [orth_norm e,h.simple,h.simple]
  have b (t : H) := pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm t) 2
  refine (add_le_add (mul_le_mul_of_nonneg_right (b y) (sq_nonneg ‖x‖))
    (mul_le_mul_of_nonneg_right (b x) (sq_nonneg ‖y‖))).trans_eq ?_
  ring

end ModularTime.Comparison.Noise
end
