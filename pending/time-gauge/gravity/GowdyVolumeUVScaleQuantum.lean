import GowdyVolumeUVModePair
import GowdyVolumeUVSumBase
import GowdyVolumeUVScale
import GowdyVolumeSubtractPhase

/-! # The two-mode Hamiltonian generates each coefficient of the local unitary -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def embed (x : Oscillator) := Mode.diagonal (fun i => x i)

theorem embed_smul (r : ℂ) (x : Oscillator) : embed (r • x) = r • (embed x) := by
  funext ⟨i,j⟩
  by_cases h : i = j <;> simp [embed,Mode.diagonal,h]

theorem constraint (x : Oscillator) : Mode.charge (embed x) = 0 := Mode.charge_diagonal _

theorem bare_equation {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (n : ℕ) (x : Oscillator) (j : ℕ × ℕ) :
    HasDerivAt (fun t => embed (bare k a t n x) j)
      (-Complex.I * Mode.H k n b (embed (bare k a b n x)) j) b := by
  have he (y : Oscillator) : -Complex.I * Mode.H k n b (embed y) j =
      Mode.diagonal (jacobi (omega k n) b y) j :=
    by
      have hd := congrFun (Mode.generator_diagonal k n b (fun i => y i)) j
      rw [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul] at hd
      unfold embed jacobi
      exact hd
  rw [he]
  simp only [bare_apply hk,embed,Mode.diagonal]
  by_cases hj : j.1 = j.2
  · simp only [if_pos hj]
    exact localOp_coeff_deriv _ _ _ _ _
  simp only [if_neg hj]
  exact hasDerivAt_const _ _

def correction (k : ℝ) (n : ℕ) (t : ℝ) := Real.exp (-t) / (4 * omega k n)

theorem theta_rate (k a b : ℝ) (n : ℕ) :
    HasDerivAt (theta (omega k n) a) (correction k n b) b := by
  unfold theta correction
  convert (((hasDerivAt_id' b).neg.exp.const_sub (Real.exp (-a))).div_const
    (4 * omega k n)) using 1
  simp only [Pi.neg_apply]
  ring

theorem dressed_equation {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (n : ℕ) (x : Oscillator)
    (j : ℕ × ℕ) :
    HasDerivAt (fun t => embed (dressed k a t n x) j)
      (-Complex.I * (Mode.H k n b (embed (dressed k a b n x)) j +
        (correction k n b : ℂ) * embed (dressed k a b n x) j)) b := by
  simp only [dressed,phased_apply,embed_smul,map_smul,Pi.smul_apply,smul_eq_mul]
  have h := (VolumeSubtract.phase_deriv (theta_rate k a b n).neg).fun_mul
    (bare_equation hk a b n x j)
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply,Complex.ofReal_neg]
  ring

#print axioms embed_smul
#print axioms constraint
#print axioms bare_equation
#print axioms correction
#print axioms theta_rate
#print axioms dressed_equation

end ADM.Gowdy.VolumeUV
