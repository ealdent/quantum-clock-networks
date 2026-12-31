import TorusQuadraticImplementRows
import TorusQuadraticAction

/-! # Uniqueness of the finite-active quadratic dynamics up to a phase -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Implement
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open AntiWick (basis basis_left)
open Fluct (Rest seat E)
variable {i : AllMode} {A : Finset Site} {B : Space →L[ℂ] Space}
  {U V : Space ≃ₗᵢ[ℂ] Space}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

open AntiWick.Infinite (neutral)
variable {s c r t : ℝ}

theorem propagate_rows (s : ℝ) (hc : c ≠ 0) (A : Finset Site) (r t : ℝ) :
    Rows s c A r t (propagate s c A r t) where
  preserves _ := propagate_preserves_regular s c A r t
  active _ hi b _ := propagate_annihilate_between s hc hi b r t
  outside j hj _ := propagate_annihilate_outside s c A r t j hj

/-- The phase is common to every input, including inputs outside the
regular domain. No regularity assumption on the inverse candidate is needed. -/
theorem Rows.phase (hu : Rows s c A r t U) (hc : c ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space, U x = z • propagate s c A r t x := by
  refine hu.unique (propagate_rows s hc A r t) ?_
  rw [propagate_reverse]
  exact fun _ => propagate_preserves_regular _ _ _ _ _

theorem Rows.neutral_iff (hu : Rows s c A r t U) (hc : c ≠ 0) (x : Space) :
    U x ∈ neutral ↔ x ∈ neutral := by
  obtain ⟨z,hz,h⟩ := hu.phase hc
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  rw [h x,neutral.smul_mem_iff hne]
  refine ⟨fun hx => ?_,propagate_neutral s c A r t⟩
  have hy := propagate_neutral s c A t r hx
  rwa [propagate_comp,propagate_self] at hy

theorem Rows.physical (hu : Rows s c A r t U) (hc : c ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : ↥neutral, U x.val = z • (physicalU s c A r t x).val := by
  obtain ⟨z,hz,h⟩ := hu.phase hc
  exact ⟨z,hz,fun x => h x.val⟩

/-- A directly observable consequence for every bounded physical measurement,
with no domain conditions on the measurement or on the input vectors. -/
theorem Rows.physical_matrix (hu : Rows s c A r t U) (hc : c ≠ 0)
    (D : ↥neutral →L[ℂ] ↥neutral) (x y : ↥neutral) :
    ⟪(⟨U x.val,(hu.neutral_iff hc _).mpr x.property⟩ : ↥neutral),
        D ⟨U y.val,(hu.neutral_iff hc _).mpr y.property⟩⟫_ℂ =
      ⟪physicalU s c A r t x,D (physicalU s c A r t y)⟫_ℂ := by
  obtain ⟨z,hz,h⟩ := hu.physical hc
  have he (w : ↥neutral) :
      (⟨U w.val,(hu.neutral_iff hc _).mpr w.property⟩ : ↥neutral) =
        z • physicalU s c A r t w := Subtype.ext (h w)
  rw [he x,he y,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_mul]

#print axioms propagate_rows
#print axioms Rows.phase
#print axioms Rows.neutral_iff
#print axioms Rows.physical_matrix
end ADM.Quantum.Osgood.Quadratic.Implement
