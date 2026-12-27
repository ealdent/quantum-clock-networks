import ClockFlow.PhaseClock
import ClockFlow.PhaseCoherent

/-! The original two-contact clock output is exactly the controlled operation followed by the calibrated one-question decoder, on the occupied input. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}

open Shifts Interference

omit [DecidableEq L] in
theorem valid (k : complete K) (t : complete T) (h : ‖z‖=1) :
    complete (scalar K T z) := by
  have e : star z*z=1 := by
    rw [← starRingEnd_apply,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      h,one_pow,Complex.ofReal_one]
  have u : (z • (1:Operator I)) ∈ unitary (Operator I) := by
    apply unitary.mem_iff.mpr
    change (z • (1:Operator I))ᴴ*(z • 1)=1 ∧ (z • (1:Operator I))*(z • 1)ᴴ=1
    simp only [conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,smul_smul,mul_comm z (star z),e,one_smul,and_self]
  rw [scalar_as]
  exact complete_through k t u

theorem aligned_clock :
    archive (through (reading true) (reading false) first) Shifts.mixture=SourceSign.fixed := by
  apply SourceSign.archive_of_columns mix_density.1.isHermitian
  rintro ⟨s,i⟩
  have p : IsStarProjection question := symmetric_sharp _ _
  cases s
  · change (Tag.factor Bool • Twin.sameBit question i)*Shifts.mixture=
      (Tag.factor Bool • Twin.record question question 1 i)*Shifts.mixture
    rw [Twin.no_insert p]
  have v := Twin.certainty mix_density.1.nonneg p first_allowed.1
    (by rw [Recall.mass,mix_density.2,Complex.one_re,mix_sure])
  change (Tag.factor Bool • (Twin.once question i*first))*Shifts.mixture=
    (Tag.factor Bool • Twin.record question question first i)*Shifts.mixture
  rw [Matrix.smul_mul,Matrix.smul_mul,Twin.aligned p v]

theorem clock_phases [Fintype D] {W : D → Operator Pair} (w : ∀ d, 0≤W d)
    (b : ∑ d, W d=Shifts.mixture) (a : D → ℂ) :
    mixture (reading true) (reading false) a W=SourceSign.fixed ↔
    ∀ d, first*W d=a d • W d := by
  rw [← aligned_clock]
  exact criterion (reading_ok true).complete (reading_ok false).complete first_allowed.1 w b

end ClockFlow.PhaseLaw
