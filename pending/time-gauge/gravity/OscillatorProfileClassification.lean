import OscillatorProfileInsertion

/-! # Exact algebraic quotient at every fixed positive reference -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200
namespace Fixed
open Moments (coord)


variable {E : Type*} [AddCommGroup E] [Module ℂ E] {a : ℝ} {J : P →ₗ[ℂ] E}

theorem Invariant.factor (h : Invariant a J) (ha : a ≠ 0) (p : P) :
    J p = form 1 p • J 1 := by
  induction p using creation_induction with
  | const z =>
    rw [←mul_one (lit z),lit_mul,map_smul,map_smul,form_one,smul_eq_mul,mul_one]
  | add p q ih ik => rw [map_add,ih,ik,map_add,add_smul]
  | scale c p ih => rw [map_smul,ih,map_smul,smul_eq_mul,smul_smul]
  | step f p _ =>
    rw [h.all_modes ha,rise_swap,d_one,map_zero,LinearMap.zero_apply,zero_smul]

theorem one_positive : Positive 1 := fun x => by rw [map_one]; exact one_pos

theorem core_one (m c : ℝ) (σ₀ σ : R) : onCore m c σ₀ σ 1 = 1 := spin_lit _ 1

theorem core_inverse (m c : ℝ) (σ₀ σ : R) (p : P) :
    onCore m c σ σ₀ (onCore m c σ₀ σ p) = p := by
  apply embed_injective
  rw [←state_core,←state_core,state_chain,state_self]

theorem core_vacuum (m c : ℝ) (σ₀ σ : R) (p : P) :
    form 1 (onCore m c σ₀ σ p) = form 1 p := by
  have h := spin_form (m • -elapsed c σ₀ σ) 1 p
  change form (onCore m c σ₀ σ 1) (onCore m c σ₀ σ p) = _ at h
  rwa [core_one] at h

theorem vacuum_spatial (X : Vec R) (m c : ℝ) (σ : R) (p : P) :
    form 1 (spatialTest X m c σ p) = 0 := by
  rw [←embed_inner,spatialTest,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    inner_sub_right,inner_smul_right,←symmetric_D,←generator_symmetric,D_one,
    generator_vacuum,map_zero,inner_zero_left,mul_zero,sub_zero]

variable {m c : ℝ} {σ : R}

/-- No boundedness, positivity or continuity is assumed on the test map.
The oscillator frequency and the clock velocity may have either sign. -/
theorem classification (hm : m ≠ 0) (hc : c ≠ 0) (hσ : Positive σ) (J : P →ₗ[ℂ] E) :
    (∀ X p, J (spatialTest X m c σ p) = 0) ↔ ∀ p, J p = form 1 p • J 1 := by
  constructor
  · intro h p
    have a : Invariant (m/(2*c)) (J.comp (onCore m c 1 σ)) := by
      intro X q
      rw [LinearMap.comp_apply,←eq_test,←spatial_intertwine _ _ _ one_positive hσ]
      exact h X _
    have b := a.factor (div_ne_zero hm (mul_ne_zero two_ne_zero hc)) (onCore m c σ 1 p)
    rwa [LinearMap.comp_apply,core_inverse,core_vacuum,LinearMap.comp_apply,core_one] at b
  · intro h X p
    rw [h,vacuum_spatial,zero_smul]

def spatialSpan (m c : ℝ) (σ : R) : Submodule ℂ P :=
  Submodule.span ℂ {p | ∃ X q, p = spatialTest X m c σ q}

theorem span_eq_ker (hm : m ≠ 0) (hc : c ≠ 0) (hσ : Positive σ) :
    spatialSpan m c σ = LinearMap.ker (form 1) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨X,q,rfl⟩
    exact vacuum_spatial X m c σ q
  · intro p hp
    have h := (classification hm hc hσ (spatialSpan m c σ).mkQ).mp
      (fun X q => (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨X,q,rfl⟩)) p
    rw [LinearMap.mem_ker.mp hp,zero_smul] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h

#print axioms Invariant.factor
#print axioms vacuum_spatial
#print axioms classification
#print axioms span_eq_ker
end Fixed
end ADM.Quantum.HalfFock.Oscillator.Profile
