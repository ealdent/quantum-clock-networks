import ModularTime.Contraction

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def account (g f : H) (c : ℝ) (x y : H × H) :=
  ⟪x.2,y.2⟫_ℂ + ⟪x.1,g⟫_ℂ * ⟪g,y.1⟫_ℂ +
    (c:ℂ)*⟪x.1,f⟫_ℂ * ⟪f,y.1⟫_ℂ = ⟪x.1,y.1⟫_ℂ

variable {g f : H} {c : ℝ} {S : Set (H × H)}

theorem on_span (m : ∀ x ∈ S, ∀ y ∈ S, account g f c x y)
    {x y : H × H} (a : x ∈ Submodule.span ℂ S) (b : y ∈ Submodule.span ℂ S) :
    account g f c x y := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => account g f c x y)
    (fun x y u v => m x u y v) ?_ ?_ ?_ ?_ ?_ ?_ a b
  · intro x _
    simp [account]
  · intro x _
    simp [account]
  · intro x y z _ _ _ h k
    simp only [account,Prod.fst_add,Prod.snd_add,inner_add_left] at *
    linear_combination h + k
  · intro x y z _ _ _ h k
    simp only [account,Prod.fst_add,Prod.snd_add,inner_add_right] at *
    linear_combination h + k
  · intro r x y _ _ h
    simp only [account,Prod.smul_fst,Prod.smul_snd,inner_smul_left] at *
    linear_combination (conj r)*h
  · intro r x y _ _ h
    simp only [account,Prod.smul_fst,Prod.smul_snd,inner_smul_right] at *
    linear_combination r*h

theorem positive_pair (x y : H) : ⟪x,y⟫_ℂ * ⟪y,x⟫_ℂ = (‖⟪y,x⟫_ℂ‖:ℂ)^2 := by
  rw [← inner_conj_symm,Complex.conj_mul']

theorem read_account {x : H × H} (m : account g f c x x) :
    ‖x.2‖^2+‖⟪g,x.1⟫_ℂ‖^2+c*‖⟪f,x.1⟫_ℂ‖^2 = ‖x.1‖^2 := by
  rw [account,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    mul_assoc,positive_pair,positive_pair] at m
  apply Complex.ofReal_injective
  push_cast
  exact m

end ModularTime.Comparison.Noise
end
