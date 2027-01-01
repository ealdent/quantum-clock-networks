import LieCompressGram

/-! # Exact finite ordered products modulo the scalar tracial term -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open Filter
open scoped Topology

variable {I E ι : Type}

theorem read_left_scale [Fintype I] (A : Mat I) (R : Mat (I × E)) (r : ℝ) :
    read (r • A) R = r • read A R := by
  ext i j
  simp only [read,of_apply,smul_apply,smul_mul_assoc,Finset.smul_sum]

variable [Fintype ι] [DecidableEq ι]

abbrev Hidden (ι E : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  Tree ι d × (Tree ι d × E)

def scaled (d : ℕ) (r : ℝ) (i : ι) := r • step d i

def high (E : Type) [DecidableEq E] (d : ℕ) (r : ℝ) (i : ι) : Mat (Hidden ι E d) :=
  amp (Tree ι d × E) (scaled d r i)

theorem scaled_hermitian (d : ℕ) (r : ℝ) (i : ι) : (scaled d r i).IsHermitian := by
  rw [IsHermitian,scaled,conjTranspose_smul,star_trivial,(step_hermitian d i).eq]

theorem scaled_trace (d : ℕ) (r : ℝ) (i : ι) : (scaled d r i).trace = 0 := by
  rw [scaled,trace_smul,step_trace,smul_zero]

theorem high_hermitian (E : Type) [DecidableEq E] (d : ℕ) (r : ℝ) (i : ι) :
    (high E d r i).IsHermitian := amp_hermitian _ (scaled_hermitian _ _ _)

theorem read_correction (d : ℕ) {F : List ι → Mat E} (hF : RealData F)
    {r : ℝ} (hr : 0 < r) (w : List ι) (hw : w.length ≤ d) :
    read (word (scaled d r) w) (perturb d F r⁻¹) = F w := by
  unfold scaled
  rw [word_scale,read_left_scale,perturb,read_hermitize d (hF.shrink_real r⁻¹) w hw,
    shrink,smul_smul,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_smul]

/-- Only an isometry is chosen to encode the data. The high generators
themselves are independent of F at every sufficiently large scale. -/
theorem hidden_moments [Fintype E] [DecidableEq E] (d : ℕ)
    {F : List ι → Mat E} (hF : RealData F) :
    ∀ᶠ r : ℝ in atTop, ∃ V : Matrix (Hidden ι E d) E ℂ,
      Vᴴ * V = 1 ∧ ∀ w : List ι, w.length ≤ d →
        compress V (word (high E d r) w) = average E (word (scaled d r) w) + F w := by
  filter_upwards [tendsto_inv_atTop_zero.eventually (gram_eventually d hF),eventually_gt_atTop 0]
    with r hh hr
  obtain ⟨G,hG⟩ := hh
  let V := factor G
  have hm (w : List ι) (hw : w.length ≤ d) :
      compress V (word (high E d r) w) = average E (word (scaled d r) w) + F w := by
    unfold V high
    rw [amp_word,read_gram hG,read_correction d hF hr w hw]
  refine ⟨V,?_,hm⟩
  have hi := hm [] (Nat.zero_le _)
  rw [word,word,compress,Matrix.mul_one,average_one,hF.empty,add_zero] at hi
  exact hi

#print axioms read_left_scale
#print axioms Hidden
#print axioms scaled
#print axioms high
#print axioms scaled_hermitian
#print axioms scaled_trace
#print axioms high_hermitian
#print axioms read_correction
#print axioms hidden_moments
end ADM.Quantum.LieCompress
