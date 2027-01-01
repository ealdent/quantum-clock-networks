import ClockFlow.PhaseSpectrum

/-! A hidden scalar phase is possible exactly for a density commuting with the proposed unitary. -/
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

def part (U R : Operator I) (i : Values U) := select U i*R

theorem total (u : U ∈ unitary (Operator I)) (R : Operator I) : ∑ i, part U R i=R := by
  simp only [part,← Matrix.sum_mul,resolves u,Matrix.one_mul]

theorem eigen_part (u : U ∈ unitary (Operator I)) (R : Operator I) (i : Values U) :
    U*part U R i=i.val • part U R i := by
  rw [part,← Matrix.mul_assoc,eigen u,Matrix.smul_mul]

theorem part_positive (u : U ∈ unitary (Operator I)) (r : 0≤R) (c : Commute U R)
    (i : Values U) : 0 ≤ part U R i := by
  have p : IsStarProjection (select U i) := Repeat.spectral_yes U i.val
  have h : Commute (select U i) R := calculus_commutes u c _
  have f : channel (select U i) R=part U R i := by
    rw [channel,show (select U i)ᴴ=select U i from p.isSelfAdjoint,Matrix.mul_assoc,
      ← h.eq,← Matrix.mul_assoc,show select U i*select U i=select U i from p.isIdempotentElem]
    rfl
  rw [← f]
  exact ((nonneg_iff_posSemidef.mp r).mul_mul_conjTranspose_same _).nonneg

theorem fixed (u : U ∈ unitary (Operator I)) (r : 0≤R) (q : U*R=z • R)
    (a : ‖z‖=1) : Commute U R := by
  have e := congrArg Matrix.conjTranspose q
  rw [conjTranspose_mul,conjTranspose_smul,(nonneg_iff_posSemidef.mp r).isHermitian.eq] at e
  have g : z*star z=1 := by
    rw [mul_comm,← starRingEnd_apply,← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq,a,one_pow,Complex.ofReal_one]
  have h : U*R*Uᴴ=R := by
    rw [q,Matrix.smul_mul,e,smul_smul,g,one_smul]
  have w := congrArg (· * U) h
  dsimp only at w
  rw [Matrix.mul_assoc _ Uᴴ,before u,Matrix.mul_one] at w
  exact w

end ClockFlow.PhaseLaw
