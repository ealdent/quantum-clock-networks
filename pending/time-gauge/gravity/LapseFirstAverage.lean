import LapseFirstPatch

/-! # First derivative contribution controlled for every bounded measurable reading -/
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

variable {l m : R} (P : Patch l m)

/-- Comparison with the spatial integral. In particular the scalar reading
can be completely discontinuous in space. -/
def Dominated (A : R →ₗ[ℝ] ℝ) := ∀ p q : R, (∀ y, |eval y p| ≤ eval y q) → |A p| ≤ avg q

theorem dominated (a : Cap.UnitField) : Dominated (Cap.smear a) := by
  intro p q h
  rw [← Cap.sample_avg]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono_ae (a.integrable p).abs (Cap.sample_int q) ?_
  filter_upwards [a.pos,a.one] with z h₁ h₂
  rw [abs_mul,abs_of_nonneg h₁]
  exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans (h _)

def kernelCoeff (A : R →ₗ[ℝ] ℝ) (x : Point) (n : ℕ) : ℝ :=
  A (cx P n) * eval x (cx P n) + A (sx P n) * eval x (sx P n)

theorem coeff_row (A : R →ₗ[ℝ] ℝ) (x : Point) (n : ℕ) :
    kernelCoeff P A x n = A (row P x n) := by
  rw [kernelCoeff,row,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem main_bound {B : ℝ} (hb : Uniform P.w B) {A : R →ₗ[ℝ] ℝ}
    (ha : Dominated A) (x : Point) (N : ℕ) :
    |pairSum (kernelCoeff (squared P) A x) N| ≤
      (N:ℝ) * (16 * B^2 * ceiling (rotor P.b) P.i P.e) := by
  have hr : pairSum (kernelCoeff (squared P) A x) N = A (pairSum (row (squared P) x) N) := by
    rw [map_pair]
    simp only [← coeff_row]
  rw [hr]
  let f := majorant (rotor P.b) P.i P.e x N
  let c := 16 * B^2
  apply (ha _ (c • f) ?_).trans
  · rw [map_smul,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mass_majorant _ _ _ _ N)
      (by unfold c; positivity : 0 ≤ c)).trans_eq (by unfold c; ring)
  intro y
  rw [row_sum,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),map_smul,smul_eq_mul]
  have hx : eval x P.w ^ 2 ≤ B ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have h₁ := mul_le_mul hx (edge_abs (rotor P.b) x y 0) (abs_nonneg _) (sq_nonneg _)
  have h₂ := point_majorant (rotor P.b) P.i P.e x y N
  rw [abs_of_nonneg (by unfold square; positivity : 0 ≤ eval y P.w ^ 2 * square _ _ _)]
  refine (mul_le_mul h₁ h₂ (by unfold square; positivity) (by positivity)).trans_eq ?_
  unfold f c
  ring

#print axioms dominated
#print axioms coeff_row
#print axioms main_bound

end ADM.LapseShell.First
