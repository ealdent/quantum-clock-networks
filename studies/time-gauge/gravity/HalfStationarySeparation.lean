import HalfStationaryQuotient
import HalfStationaryStates

/-!
# Normalized order-preserving joint states separate the whole quotient

This is a statement about the common kernel of linear amplitudes.
It does not pass multiplication of representatives to that quotient.
-/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight Polynomial
open HalfFock (P)
open HalfFock.Variance HalfFock.Moments
open scoped NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1250000

variable (u : Interaction) (r : Critical u)

theorem gaussian_eval (a : ℝ) (p : Test u) :
    gaussian u r a p = (physical u r p).eval ((a : ℂ)^2) := by
  rw [gaussian,LinearMap.comp_apply,physical_at,poly_eval]

theorem gaussian_separation (p : Test u) :
    p ∈ constraints u r ↔ ∀ a : ℝ, gaussian u r a p = 0 := by
  rw [in_constraints,physical_at,poly_zero_iff]
  rfl

theorem ordered_separation (p : Test u) :
    p ∈ constraints u r ↔
      ∀ J : Test u →ₗ[ℂ] ℂ, Joint u r J → OrderPositive J → J (start _) = 1 → J p = 0 := by
  constructor
  · intro hp J hj _ _
    exact (constraints_le u r J).mpr hj hp
  intro h
  apply (gaussian_separation u r p).mpr
  intro a
  obtain ⟨hj,ho,hu⟩ := gaussian_state u r a
  exact h _ hj ho hu

theorem clock_pair (f g : R) :
    physical u r (Weight.insert (clock u f) (Weight.insert (clock u g) (start _))) =
      X * C (HalfFock.B f g) := by
  rw [physical_at,surface_clock u r (clock u f) rfl,surface_clock u r (clock u g) rfl,
    surface_start,mul_one,poly_pair]

theorem one_pair_iff {J : Test u →ₗ[ℂ] ℂ} (hj : Joint u r J) (hp : SquarePositive J)
    (hu : J (start _) = 1) {f g : R}
    (hf : HalfFock.B f f = 1) (hg : HalfFock.B g g = 1) (hfg : HalfFock.B f g = 0) :
    J (scalarSection u (HalfFock.field f ^ 2 * HalfFock.field g ^ 2)) =
        J (scalarSection u (HalfFock.field f ^ 2)) * J (scalarSection u (HalfFock.field g ^ 2)) ↔
      J = gaussian u r (Real.sqrt (variance (J.comp (scalarSection u)))) := by
  have h := one_pair (scalar_invariant u r hj) (scalar_positive u hp) (scalar_normalized u hu)
    hf hg hfg
  refine h.trans ⟨fun he => ?_, fun he => ?_⟩
  · have k := normal_factor u r (spatial_drops u r hj.2) hj.1
    rw [he] at k
    exact k.symm
  apply LinearMap.ext
  intro p
  exact (LinearMap.congr_fun he (scalarSection u p)).trans
    (by rw [gaussian,LinearMap.comp_apply,scalar_right])

/-- A normalized ordered solution with any prescribed nonnegative unit
clock variance. In particular this covers a strictly positive quartic
coupling and zero scalar mass simultaneously. -/
theorem quartic_clock (m k v : ℝ) (hv : 0 ≤ v) :
    ∃ J : Test (Interaction.quartic m k) →ₗ[ℂ] ℂ,
      Joint _ (quartic_critical m k) J ∧ OrderPositive J ∧ J (start _) = 1 ∧
      J (scalarSection _ (HalfFock.field 1 ^ 2)) = (v : ℂ) := by
  obtain ⟨hj,ho,hu⟩ := gaussian_state _ (quartic_critical m k) (Real.sqrt v)
  exact ⟨_,hj,ho,hu,by rw [gaussian_unit_probe,← Complex.ofReal_pow,Real.sq_sqrt hv]⟩

/-- The physical equations and order alone do not select a pure scale. -/
theorem not_single_scale :
    ∃ J : Test u →ₗ[ℂ] ℂ, Joint u r J ∧ OrderPositive J ∧ J (start _) = 1 ∧
      ∀ a : ℝ, J ≠ gaussian u r a := by
  obtain ⟨ℓ,hi,hp,hu,_,hne⟩ := two_scales
  refine ⟨_,joint_lift u r hi,ordered_lift u r hi hp,?_,?_⟩
  · rw [LinearMap.comp_apply,surface_start,hu]
  intro a e
  apply hne a
  apply LinearMap.ext
  intro p
  have h := LinearMap.congr_fun e (scalarSection u p)
  rwa [gaussian,LinearMap.comp_apply,LinearMap.comp_apply,scalar_right] at h

#print axioms quartic_clock
#print axioms not_single_scale
#print axioms gaussian_separation
#print axioms ordered_separation
#print axioms clock_pair
#print axioms one_pair_iff
end ADM.Quantum.Stationary
