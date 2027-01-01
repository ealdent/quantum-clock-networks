import DensityCovForms
import VariationCell

/-! # Positive covariant transition kernels

The conclusions hold in a real inner product space without completeness,
density, or continuity hypotheses. A complex target may be viewed as real.
-/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {w : ℝ} {j : R →ₗ[ℝ] E}

theorem Invariant.zero (H : Invariant w j) (hhalf : w ≠ 1/2) (hone : w ≠ 1) : j = 0 :=
  LinearMap.ext fun f => inner_self_eq_zero.mp (H.ward.zero hhalf hone f f)

theorem Invariant.one_deriv (H : Invariant 1 j) (i : Fin 3) (f : R) :
    j (chart.d i f) = 0 :=
  inner_self_eq_zero.mp (H.ward.one_deriv i f _)

theorem Invariant.one (H : Invariant 1 j) (f : R) : j f = avg f • j 1 :=
  average_unique j H.one_deriv f

theorem Invariant.half (H : Invariant (1/2) j) (f g : R) :
    ⟪j f,j g⟫_ℝ = ‖j 1‖^2 * avg (f*g) := by
  simpa only [kernel_apply,real_inner_self_eq_norm_sq] using H.ward.half f g

theorem Invariant.half_norm (H : Invariant (1/2) j) (f : R) :
    ‖j f‖^2 = ‖j 1‖^2 * avg (f*f) := by
  rw [← real_inner_self_eq_norm_sq,H.half]

theorem Invariant.unit_detects (H : Invariant w j) (h : j 1 = 0) : j = 0 := by
  by_cases hh : w = 1/2
  · subst w
    apply LinearMap.ext
    intro f
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [H.half,h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
  by_cases ho : w = 1
  · subst w
    exact LinearMap.ext fun f => (H.one f).trans (by rw [h,smul_zero]; rfl)
  exact H.zero hh ho

theorem Invariant.half_injective (H : Invariant (1/2) j) (hne : j ≠ 0) :
    Function.Injective j := by
  have hj : j 1 ≠ 0 := fun h => hne (H.unit_detects h)
  intro f g e
  have h := H.half (f-g) (f-g)
  rw [map_sub,e,sub_self,inner_zero_left] at h
  exact sub_eq_zero.mp (avg_square _
    ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hj))))

theorem invariant_half {c : ℝ} (h : ∀ f g, ⟪j f,j g⟫_ℝ = c * avg (f*g)) :
    Invariant (1/2) j := ward_half (B := kernel j) h

theorem invariant_one (u : E) (h : ∀ f, j f = avg f • u) : Invariant 1 j := by
  intro i a f g
  rw [rho_full,rho_full,h,h (chart.d i (a*g)),stokes,stokes,zero_smul,inner_zero_left,
    inner_zero_right,zero_add]

theorem invariant_iff : Invariant w j ↔ j = 0 ∨
    (w = 1/2 ∧ ∀ f g, ⟪j f,j g⟫_ℝ = ‖j 1‖^2 * avg (f*g)) ∨
    (w = 1 ∧ ∀ f, j f = avg f • j 1) := by
  constructor
  · intro H
    by_cases hh : w = 1/2
    · subst w
      exact Or.inr (Or.inl ⟨rfl,H.half⟩)
    by_cases ho : w = 1
    · subst w
      exact Or.inr (Or.inr ⟨rfl,H.one⟩)
    exact Or.inl (H.zero hh ho)
  · rintro (rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · intro i a f g
      simp
    · exact invariant_half h
    · exact invariant_one _ h

#print axioms Invariant.zero
#print axioms Invariant.one_deriv
#print axioms Invariant.one
#print axioms Invariant.half
#print axioms Invariant.half_norm
#print axioms Invariant.unit_detects
#print axioms Invariant.half_injective
#print axioms invariant_iff
end ADM.Quantum.DensityCov
