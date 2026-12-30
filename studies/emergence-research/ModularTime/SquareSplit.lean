import ModularTime.PhaseError

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise

theorem metric_split {d : ℝ} {c : ℂ} (p : 0 < d) (n : c ≠ 0) (a u : ℂ) :
    ‖a+conj c*u‖^2 / (1+‖c‖^2/d) + ‖a-(d:ℂ)/c*u‖^2/(1+d/‖c‖^2) =
      ‖a‖^2 + d*‖u‖^2 := by
  have t : ∀ z : ℂ, ((‖z‖^2 : ℝ):ℂ) = conj z*z :=
    fun z => by rw [Complex.ofReal_pow,Complex.conj_mul']
  have m := norm_pos_iff.mpr n
  have r : conj c ≠ 0 := (map_ne_zero _).mpr n
  field_simp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,t,
    map_add,map_sub,map_mul,map_div₀,starRingEnd_self_apply,Complex.conj_ofReal]
  field_simp
  ring

end ModularTime.Comparison.Noise
end
