import ChernFactor

/-! # All square-positive solutions on the connection domain

One fixed unit-lapse equation suffices. Every such solution satisfies
all the other local equations, with arbitrary couplings, because the
entire discarded ideal is null. -/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ Weight Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

def PositiveMoments (m : ℂ[X] →ₗ[ℂ] ℂ) :=
  ∀ P : ℂ[X], OrderTest.Nonneg (m (P.map (starRingEnd ℂ) * P))

variable {ℓ : Test →ₗ[ℂ] ℂ} {u : Interaction} {Λ : ℝ} {c : ℂ}

theorem drops_of_solves (hs : SquarePositive ℓ) (h : Solves ℓ u Λ 1 c) : Drops ℓ := by
  have v : Allowed metric.v := by simpa only [smeared_one] using volume_allowed 1
  exact fun _ ha p => h.active_ideal hs v (Or.inl ha) ha.active p

theorem moments (hs : SquarePositive ℓ) : PositiveMoments (ℓ.comp liftPolynomial) := by
  intro P
  rw [LinearMap.comp_apply,lift_mul,lift_conj]
  exact hs (liftPolynomial P)

theorem moments_comp {m : ℂ[X] →ₗ[ℂ] ℂ} (hm : PositiveMoments m) :
    SquarePositive (m.comp polynomial) := by
  intro p
  change OrderTest.Nonneg (m (polynomial (OrderTest.square p)))
  rw [show polynomial (OrderTest.square p) = _ from polynomial_square p]
  exact hm _

theorem drops_all (h : Drops ℓ) (u : Interaction) (Λ : ℝ) (N : R) :
    Solves ℓ u Λ N 0 := by
  intro p
  refine ⟨((stable 0).normal_silent u Λ N p.property).mem,?_⟩
  change ℓ ((stable 0).normalOp u Λ N p) = _
  rw [normal_form _ ℓ h,polynomial_normal,map_zero,map_zero,zero_mul]

theorem drops_spatial (h : Drops ℓ) (p : Test) :
    (∀ X, ℓ ((stable 0).tangentOp X p) = 0) ∧
    (∀ N M, ℓ ((stable 0).deformOp N M p) = 0) := by
  constructor
  · intro X
    rw [normal_form _ ℓ h,polynomial_tangent,map_zero,map_zero]
  · intro N M
    rw [normal_form _ ℓ h,polynomial_deform,map_zero,map_zero]

theorem eigen_zero (hs : SquarePositive ℓ) (h : Solves ℓ u Λ 1 c) (hl : ℓ ≠ 0) : c = 0 := by
  obtain ⟨hp,e⟩ := h (start Allowed)
  obtain ⟨_,f⟩ := drops_all (drops_of_solves hs h) u Λ 1 (start Allowed)
  rw [zero_mul] at f
  exact (mul_eq_zero.mp (e.symm.trans f)).resolve_right (fun z => hl (hs.unit_zero z))

theorem classify (u : Interaction) (Λ : ℝ) (ℓ : Test →ₗ[ℂ] ℂ) :
    SquarePositive ℓ ∧ Solves ℓ u Λ 1 0 ↔
      ∃! m : ℂ[X] →ₗ[ℂ] ℂ, PositiveMoments m ∧ ℓ = m.comp polynomial := by
  constructor
  · rintro ⟨hs,h⟩
    have hd := drops_of_solves hs h
    refine ⟨ℓ.comp liftPolynomial,⟨moments hs,LinearMap.ext fun p => normal_form p ℓ hd⟩,?_⟩
    intro m e
    apply LinearMap.ext
    intro P
    rw [LinearMap.comp_apply,e.2,LinearMap.comp_apply,polynomial_lift]
  · rintro ⟨m,⟨hm,rfl⟩,_⟩
    exact ⟨moments_comp hm,drops_all (by
      intro a ha p
      rw [LinearMap.comp_apply,poly_base ha,map_zero]) _ _ _⟩

/-- Algebraic squares separate the surviving polynomial quotient. -/
theorem common_kernel (u : Interaction) (Λ : ℝ) (p : Test) :
    polynomial p = 0 ↔
      ∀ ℓ : Test →ₗ[ℂ] ℂ, SquarePositive ℓ → Solves ℓ u Λ 1 0 → ℓ p = 0 := by
  constructor
  · intro e ℓ hs h
    rw [normal_form p ℓ (drops_of_solves hs h),e,map_zero,map_zero]
  · intro h
    apply (polynomial_zero_iff _).mpr
    exact fun t => h (character t) (evalAt_squares _) (solves_zero (stable t) _ _ _)

#print axioms drops_of_solves
#print axioms moments
#print axioms moments_comp
#print axioms drops_all
#print axioms drops_spatial
#print axioms eigen_zero
#print axioms classify
#print axioms common_kernel
end ADM.Quantum.Chern
