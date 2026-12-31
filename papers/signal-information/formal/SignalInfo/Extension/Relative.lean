import SignalInfo.Extension.Overlap

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def logSupport {X : CMat E} (x : X.PosSemidef) :=
  inBasis x.isHermitian.eigenvectorUnitary (Real.log ∘ x.isHermitian.eigenvalues)

/-- Lindblad's finite trace correction. Used only for a corner against
its own positive-prior average, whose kernel is contained in its kernel. -/
def relative {X Y : CMat E} (x : X.PosSemidef) (y : Y.PosSemidef) :=
  -vNEntropy x.isHermitian - (X * logSupport y).trace.re - X.trace.re + Y.trace.re

theorem selfTerm {X : CMat E} (x : X.PosSemidef) :
    (X * logSupport x).trace.re = -vNEntropy x.isHermitian := by
  have h : X = inBasis x.isHermitian.eigenvectorUnitary x.isHermitian.eigenvalues :=
    spec x.isHermitian
  have t := congrArg (fun A => (A * logSupport x).trace.re) h
  dsimp only at t
  rw [t,logSupport,inBasis_mul,traceBasis,Complex.ofReal_re]
  rw [vNEntropy,neg_neg]
  rfl

variable {p : Fin n → ℝ} {R : Fin n → Density}

def mean (p : Fin n → ℝ) (R : Fin n → Density) (m : ℕ) :=
  ∑ i, p i • corner (R i) m

theorem meanPos (hp : ∀ i, 0 < p i) (R : Fin n → Density) (m : ℕ) :
    (mean p R m).PosSemidef :=
  (sum_nonneg fun i _ => ((R i).pos m |>.smul (hp i).le).nonneg).posSemidef

/-- No component sees mass on the zero eigenspace of its average. -/
theorem kernel (hp : ∀ i, 0 < p i) (R : Fin n → Density) (m : ℕ) (v : Fin m → ℂ)
    (h : mean p R m *ᵥ v = 0) (i : Fin n) : corner (R i) m *ᵥ v = 0 := by
  have z := ((meanPos hp R m).dotProduct_mulVec_zero_iff v).mpr h
  rw [mean,Matrix.sum_mulVec,dotProduct_sum] at z
  have a (j : Fin n) : 0 ≤ star v ⬝ᵥ (p j • corner (R j) m) *ᵥ v :=
    ((R j).pos m |>.smul (hp j).le).2 v
  have e := (sum_eq_zero_iff_of_nonneg (fun j _ => a j)).mp z i (mem_univ i)
  have b := (((R i).pos m |>.smul (hp i).le).dotProduct_mulVec_zero_iff v).mp e
  rw [smul_mulVec] at b
  exact (smul_eq_zero.mp b).resolve_left (hp i).ne'

def cutD (R : Fin n → Density) (hp : ∀ i, 0 < p i) (m : ℕ) (i : Fin n) :=
  relative ((R i).pos m) (meanPos hp R m)

theorem sumD (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → Density) (m : ℕ) :
    ∑ i, p i * cutD R hp m i = vNEntropy (meanPos hp R m).isHermitian -
      ∑ i, p i * vNEntropy ((R i).pos m).isHermitian := by
  have a := selfTerm (meanPos hp R m)
  have t : (mean p R m).trace.re = ∑ i, p i * (corner (R i) m).trace.re := by
    simp only [mean,trace_sum,Complex.re_sum,trace_smul,Complex.smul_re,smul_eq_mul]
  change ((∑ i, p i • corner (R i) m) * logSupport (meanPos hp R m)).trace.re = _ at a
  simp only [Matrix.sum_mul,trace_sum,Complex.re_sum,Matrix.smul_mul,trace_smul,
    Complex.smul_re,smul_eq_mul] at a
  simp only [cutD,relative,mul_add,mul_sub,mul_neg,sum_add_distrib,sum_sub_distrib,
    sum_neg_distrib,← Finset.sum_mul,sp,one_mul]
  unfold corner at a t
  linarith

end SignalRead.Extension
