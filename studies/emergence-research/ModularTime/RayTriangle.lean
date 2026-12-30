import ModularTime.Angles

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {x y g : H}

theorem angle (a : ‖x‖ = 1) (b : ‖y‖ = 1) :
    ‖⟪y,x⟫_ℂ‖^2+separate x y^2 = 1 := by rw [separate_sq a b];ring

theorem absolute (e : ‖g‖ = 1) (a : ‖x‖ = 1) (b : ‖y‖ = 1) :
    |‖⟪y,x⟫_ℂ‖-‖⟪g,x⟫_ℂ‖*‖⟪g,y⟫_ℂ‖| ≤ separate x g*separate y g := by
  have m := abs_norm_sub_norm_le ⟪y,x⟫_ℂ (⟪y,g⟫_ℂ*⟪g,x⟫_ℂ)
  rw [sub_eq_iff_eq_add.mpr ((scalar_split e y x).trans (add_comm _ _)),
    norm_mul,← inner_conj_symm y g,RCLike.norm_conj,mul_comm] at m
  rw [← off_norm a e,← off_norm b e,mul_comm ‖off g x‖]
  exact m.trans (norm_inner_le_norm _ _)

theorem triangle (a : ‖x‖ = 1) (e : ‖g‖ = 1) (b : ‖y‖ = 1) :
    separate x y ≤ separate x g + separate y g := by
  have u := (abs_le.mp (absolute e a b)).1
  exact triangle_scalar (separate_nonneg _ _) (separate_nonneg _ _) (angle a e)
    (angle b e) (angle a b) (norm_nonneg _) (norm_nonneg _) (by linarith)

def prob (g x : H) := ‖⟪g,x⟫_ℂ‖^2

theorem measured (e : ‖g‖ = 1) (a : ‖x‖ = 1) (b : ‖y‖ = 1) :
    (prob g x-prob g y)^2 ≤ separate x y^2 ∧
    (prob g x-prob g y)^2 ≤ 2*separate x y^2*(prob g x+prob g y-2*prob g x*prob g y) :=
  probability_scalar (separate_nonneg _ _) (separate_nonneg _ _) (angle a e) (angle b e)
    (angle a b) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (abs_le.mp (absolute e a b)).2

end ModularTime.Comparison.Noise
end
