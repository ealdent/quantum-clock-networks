import TorusSignalSlots

/-! # Recover the cubic test by four matrix elements in the physical space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
variable (g : Fin 5) (j : Site)

abbrev Action := ↥neutral →L[ℂ] ↥neutral

def score (A : Action) (p q : Bool) : ℝ :=
  (⟪state g j true p,A (state g j false q)⟫_ℂ).re

def read (A : Action) : ℝ :=
  score g j A true true - score g j A false false -
    score g j A true false - score g j A false true

variable (f : Labels → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (hi : ∀ i : I, Invariant (component i) f)

def integrand (p q : Bool) (z : Labels) : ℂ :=
  coeff (slot g j true p) z * (f z : ℂ) * conj (coeff (slot g j false q) z)

include hf hC in
theorem integrand_int (p q : Bool) : Integrable (integrand g j f p q) (law AllMode) := by
  have h := weak_integrable f hf hC (basis AllMode (slot g j true p)) (basis AllMode (slot g j false q))
  rw [analyze_basis,analyze_basis] at h
  refine h.congr ?_
  filter_upwards [mode_ae (slot g j true p),mode_ae (slot g j false q)] with z hp hq
  simp only [integrand,hp,hq,starRingEnd_self_apply]

theorem integrand_weight (z : Labels) :
    (integrand g j f true true z - integrand g j f false false z -
      integrand g j f true false z - integrand g j f false true z).re = weight g j z * f z := by
  have he : integrand g j f true true z - integrand g j f false false z -
      integrand g j f true false z - integrand g j f false true z =
      shear g z * (kernel j z : ℂ) * (f z : ℂ) := by
    simp only [integrand,slot_coeff,↓reduceIte,Bool.false_eq_true,
      Gaussian.kernel_complex,map_mul,map_one]
    ring
  rw [he,Complex.mul_re,Complex.mul_re]
  simp [weight]

theorem read_physical : read g j (physical f hf hC hi) = witness g j f := by
  simp only [read,score,state,physical_matrix,matrix,← Complex.sub_re]
  have h := integrand_int g j f hf hC
  change ( (∫ z, integrand g j f true true z ∂law AllMode) -
    (∫ z, integrand g j f false false z ∂law AllMode) -
    (∫ z, integrand g j f true false z ∂law AllMode) -
    (∫ z, integrand g j f false true z ∂law AllMode)).re = _
  rw [← integral_sub (h true true) (h false false),
    ← integral_sub ((h true true).sub' (h false false)) (h true false),
    ← integral_sub (((h true true).sub' (h false false)).sub' (h true false)) (h false true),
    ← RCLike.re_to_complex,← integral_re
      ((((h true true).sub' (h false false)).sub' (h true false)).sub' (h false true))]
  exact integral_congr_ae (Eventually.of_forall (integrand_weight g j f))

#print axioms read_physical
end ADM.Quantum.AntiWick.Infinite.Signal
