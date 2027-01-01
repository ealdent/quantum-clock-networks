import TorusBoundaryMenu

/-! # A matching order lower bound on binary resolution -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open Filter Set
open AntiWick.Infinite.Ray (Approx)
open TorusTomography (Probe unit unit_norm)
open scoped InnerProductSpace ComplexConjugate
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open TorusRead (read read_mem probability_stable)
open AntiWick.Infinite.Ray (approximate_phase)
variable [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE
variable (A : TorusUnitary.Path E) (κ s : ℝ) {r t M : ℝ}

theorem motion_bound (hr : r ≤ t) (hM : ∀ v ∈ Icc r t, ‖A.H v‖ ≤ M)
    {x : E} (hx : ‖x‖ = 1) :
    ‖A.U κ s r x - A.U κ s t x‖ ≤ |κ| * M * (t-r) := by
  let y := A.U κ s r x
  have hy : ‖y‖ = 1 := (A.U_norm κ s r x).trans hx
  have hh (v : ℝ) (hv : v ∈ Icc r t) : ‖A.H v y - ((0 : ℝ) : ℂ) • y‖ ≤ M := by
    simpa only [Complex.ofReal_zero,zero_smul,sub_zero,hy,mul_one] using
      ((A.H v).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hM v hv) (norm_nonneg _))
  have h := approximate_phase A κ hr (fun _ => 0) continuousOn_const y hh
  simpa [y,A.U_cocycle,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr)] using h

theorem single_read_bound (hr : r ≤ t) (hM : ∀ v ∈ Icc r t, ‖A.H v‖ ≤ M)
    {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    |read A κ s p x r - read A κ s p x t| ≤ 2 * (|κ| * M * (t-r)) :=
  (probability_stable hp ((A.U_norm κ s r x).trans hx)
    ((A.U_norm κ s t x).trans hx)).trans
      (mul_le_mul_of_nonneg_left (motion_bound A κ s hr hM hx) zero_le_two)

#print axioms motion_bound
#print axioms single_read_bound

end ADM.Quantum.TorusAtlas.Clip.Boundary
