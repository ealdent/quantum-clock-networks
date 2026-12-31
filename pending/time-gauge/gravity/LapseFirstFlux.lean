import LapseFirstSupport

/-! # Spatial fluxes with integrable coefficients need no classical derivatives -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Cap (ν Cell sample)

def size (g : Cell → ℝ) := ∫ y, |g y| ∂ν

def normBill (X : Fin 3 → Cell → ℝ) (b : Cell → ℝ) :=
  (∑ i, size (X i)) + size b

/-- An $L^1$ flux and a zeroth order residual. The minus signs are chosen
to agree with the weak determinant variation. -/
def Transport (T : R →ₗ[ℝ] ℝ) (X : Fin 3 → Cell → ℝ) (b : Cell → ℝ) :=
  (∀ i, Integrable (X i) ν) ∧ Integrable b ν ∧
    ∀ p, T p = -(∑ i, ∫ y, sample (chart.d i p) y * X i y ∂ν) -
      ∫ y, sample p y * b y ∂ν

theorem weak_bound {g : Cell → ℝ} (h : Integrable g ν) {p : R} {B : ℝ}
    (hp : Uniform p B) : |∫ y, sample p y * g y ∂ν| ≤ B * size g := by
  rw [size,← integral_const_mul]
  have h₀ (x : Cell) : |sample p x * g x| ≤ B * |g x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp _) (abs_nonneg _)
  apply abs_integral_le_integral_abs.trans
  have hi : Integrable (fun x => sample p x * g x) ν := by
    apply (h.abs.const_mul B).mono' ((Cap.sample_cont p).aestronglyMeasurable.mul
      h.aestronglyMeasurable)
    exact Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h₀ x)
  exact integral_mono hi.abs (h.abs.const_mul B) h₀

theorem Transport.bound {T : R →ₗ[ℝ] ℝ} {X : Fin 3 → Cell → ℝ} {b : Cell → ℝ}
    (h : Transport T X b) {p : R} {B : ℝ} (hp : FirstTest p B) :
    |T p| ≤ B * normBill X b := by
  rw [h.2.2,normBill,mul_add,mul_sum]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  exact add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    weak_bound (h.1 i) (hp.2 i))) (weak_bound h.2.1 hp.1)

#print axioms weak_bound
#print axioms Transport.bound

end ADM.LapseShell.First
