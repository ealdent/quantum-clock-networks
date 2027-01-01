import SplitRelabelGroup

/-! # Characterization with a reference copy of the original Hilbert space -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


theorem vacuum_input_ne_zero : embed 1 ≠ 0 := by
  intro hv
  have hp := SplitWick.Grid.gram_pos (one_ne_zero : (1 : Moment.CellPoly) ≠ 0)
  rw [←realizes.inner,hv,inner_zero_left,Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- An intertwiner that takes even one nonzero vector from one copy into any
single copy must preserve every variance. Neither copy has to be at zero. -/
theorem variance_of_copy_intertwiner (A : R ≃+ R) (U : K ≃ₗᵢ[ℂ] K)
    (hT : ∀ f z, U (T f z) = T (A f) (U z))
    {f g : R} {x y : Space} (hx : x ≠ 0) (he : U (η f x) = η g y) :
    ∀ h, variance (A h) = variance h := by
  have hy := congrArg norm he
  rw [U.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map] at hy
  intro h
  have hd : ‖T (A h) (η g y) - T 0 (η g y)‖^2 =
      ‖T h (η f x) - T 0 (η f x)‖^2 := by
    rw [T_zero,T_zero,←he,←hT,←map_sub,U.norm_map]
  rw [displacement,displacement,sub_zero,sub_zero,←hy] at hd
  have hh := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)) hd
  have ht : Real.exp (-variance (A h) / 2) = Real.exp (-variance h / 2) := by linarith
  linarith [Real.exp_injective ht]

theorem exists_unique_relabel_iff (A : R ≃+ R) :
    (∃! U : K ≃ₗᵢ[ℂ] K, (∀ x, U (η 0 x) = η 0 x) ∧
      ∀ f z, U (T f z) = T (A f) (U z)) ↔
    ∀ f, variance (A f) = variance f := by
  constructor
  · rintro ⟨U,⟨h₀,hT⟩,_⟩
    exact variance_of_copy_intertwiner A U hT vacuum_input_ne_zero (h₀ _)
  intro hA
  exact ⟨relabel A hA,⟨relabel_zero A hA,relabel_T A hA⟩,
    fun U h => relabel_unique A hA U h.1 h.2⟩

#print axioms vacuum_input_ne_zero
#print axioms variance_of_copy_intertwiner
#print axioms exists_unique_relabel_iff
end ADM.Split.Finite.GNS
