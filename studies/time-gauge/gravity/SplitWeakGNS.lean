import SplitWeakGNSLimit

/-! # The limiting variance obstructs a fixed projective intertwiner -/

noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance V)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {ι : Type*} {l : Filter ι} {u w : ι → R} {v r : ℝ}

variable [l.NeBot]

/-- A vanishing intertwining error on just one vector with nonzero image suffices.
Only the magnitudes of the varying phase factors must approach one. -/
theorem WeakVariance.approximate_eq (hu : WeakVariance l u v) (hw : WeakVariance l w r)
    (A : K →L[ℂ] K) {x : K} (hx : A x ≠ 0)
    (z : ι → ℂ) (hz : Tendsto (fun i => ‖z i‖) l (𝓝 1))
    (hA : Tendsto (fun i => ‖A (T (u i) x) - z i • T (w i) (A x)‖) l (𝓝 0)) :
    v = r := by
  have h₁ := hu.weak (A.adjoint (A x)) x
  simp only [ContinuousLinearMap.adjoint_inner_left] at h₁
  have h₂ := hw.weak (A x) (A x)
  have hd : Tendsto (fun i => ⟪A x,A (T (u i) x)⟫_ℂ -
      z i * ⟪A x,T (w i) (A x)⟫_ℂ) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := hA.const_mul ‖A x‖
    rw [mul_zero] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
    rw [←inner_smul_right,←inner_sub_right]
    exact norm_inner_le_norm _ _
  have ha := (h₁.sub hd).norm
  simp only [sub_sub_cancel,sub_zero,norm_mul] at ha
  have eq := tendsto_nhds_unique ha (hz.mul h₂.norm)
  rw [one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at eq
  have hn : ‖⟪A x,A x⟫_ℂ‖ ≠ 0 := norm_ne_zero_iff.mpr (inner_self_eq_zero.not.mpr hx)
  have he := Real.exp_injective (mul_right_cancel₀ hn eq)
  linarith

/-- A time-independent bounded linear map cannot change the limiting variance. -/
theorem WeakVariance.intertwiner_eq (hu : WeakVariance l u v) (hw : WeakVariance l w r)
    (A : K →L[ℂ] K) (hA : A ≠ 0) (z : ι → ℂ) (hz : ∀ᶠ i in l, ‖z i‖ = 1)
    (he : ∀ᶠ i in l, ∀ x, A (T (u i) x) = z i • T (w i) (A x)) : v = r := by
  obtain ⟨x,hx⟩ : ∃ x, A x ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  refine hu.approximate_eq hw A hx z (tendsto_const_nhds.congr' (hz.mono fun _ hi => hi.symm)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with i hi
  rw [hi x,sub_self,norm_zero]

theorem WeakVariance.unitary_eq (hu : WeakVariance l u v) (hw : WeakVariance l w r)
    (U : K ≃ₗᵢ[ℂ] K) (z : ι → ℂ) (hz : ∀ᶠ i in l, ‖z i‖ = 1)
    (hU : ∀ᶠ i in l, ∀ x, U (T (u i) x) = z i • T (w i) (U x)) : v = r := by
  refine hu.intertwiner_eq hw U.toLinearIsometry.toContinuousLinearMap ?_ z hz hU
  intro hz
  have h : U (η 0 (embed 1)) = U 0 := by
    rw [map_zero]
    exact DFunLike.congr_fun hz _
  have he : embed 1 = 0 := (η 0).injective ((U.injective h).trans (map_zero _).symm)
  have hu := reference_unit
  rw [he,inner_zero_left] at hu
  exact zero_ne_one hu

/-- The phase may depend on the index, and the intertwining may start on any tail. -/
theorem WeakVariance.no_unitary (hu : WeakVariance l u v) (hw : WeakVariance l w r)
    (hne : v ≠ r) :
    ¬ ∃ (U : K ≃ₗᵢ[ℂ] K) (z : ι → ℂ), (∀ᶠ i in l, ‖z i‖ = 1) ∧
      ∀ᶠ i in l, ∀ x, U (T (u i) x) = z i • T (w i) (U x) := by
  rintro ⟨U,z,hz,hU⟩
  exact hne (hu.unitary_eq hw U z hz hU)

#print axioms WeakVariance.approximate_eq
#print axioms WeakVariance.intertwiner_eq
#print axioms WeakVariance.unitary_eq
#print axioms WeakVariance.no_unitary

end ADM.Split.Finite.GNS
