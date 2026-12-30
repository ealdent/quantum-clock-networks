import ModularTime.PairedEstimate

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {u v : H}

theorem along (a : u ≠ 0) :
    ‖⟪unitRay u,u⟫_ℂ‖ = ‖u‖ := by
  rw [unitRay,inner_smul_left,norm_mul,RCLike.norm_conj,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),square_ip,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
  field_simp

theorem off_foot (a : u ≠ 0) (v : H) :
    ⟪off (unitRay u) v,u⟫_ℂ = 0 := by
  have g := flip (orth (norm1 (normalized a)) v)
  have l : u = (‖u‖:ℂ) • unitRay u := by
    rw [unitRay,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a)),
      one_smul]
  conv_lhs => rhs; rw [l]
  rw [inner_smul_right,g,mul_zero]

theorem off_square (a : u ≠ 0) (v : H) :
    ‖⟪off (unitRay u) v,v⟫_ℂ‖ = ‖off (unitRay u) v‖^2 := by
  rw [off_left,← off_mass (norm1 (normalized a)),Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

theorem area_vector (a : u ≠ 0) (v : H) :
    ‖off (unitRay u) v‖^2*‖u‖^2 = ‖v‖^2*‖u‖^2-‖⟪u,v⟫_ℂ‖^2 := by
  rw [off_mass (norm1 (normalized a)),unitRay,inner_smul_left,norm_mul,
    RCLike.norm_conj,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  field_simp

end ModularTime.Comparison.Noise
end
