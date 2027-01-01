import TorusGravitonFidelityColumn

/-! # A contractive geometric factor and its exact boundary defect -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
variable {i : Site} {L n : ℕ} {x : ↥neutral} {z : ℂ}

/-- Multiplying the geometric column by the normalisation of the infinite disk vector
makes the finite factor a contraction, including on the unit circle. -/
def waveFactor (i : Site) (L : ℕ) (z : ℂ) : End :=
  (Real.sqrt (1-‖z‖^2) : ℂ) • waveColumn i L z

theorem wave_sqrt_mul (hz : ‖z‖ ≤ 1) :
    ((Real.sqrt (1-‖z‖^2) : ℂ) * Real.sqrt (1-‖z‖^2)) = ((1-‖z‖^2 : ℝ):ℂ) := by
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt]
  exact sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz)

theorem wave_sum (L : ℕ) (z : ℂ) :
    (1-‖z‖^2) * ∑ m ∈ Finset.range L, ‖z‖^(2*m) = 1-‖z‖^(2*L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.mul_succ,pow_add]
    ring

theorem waveFactor_inner (i : Site) (L : ℕ) (hz : ‖z‖ ≤ 1) :
    (waveFactor i L z).adjoint * waveFactor i L z =
      ((1-‖z‖^(2*L) : ℝ):ℂ) • restricted i 0 0 := by
  rw [waveFactor,map_smulₛₗ,Complex.conj_ofReal,wave_smul_mul,wave_mul_smul,smul_smul,
    wave_sqrt_mul hz,waveColumn_inner,← Finset.sum_smul,smul_smul,← Complex.ofReal_sum,
    ← Complex.ofReal_mul,wave_sum]

theorem waveFactor_norm (i : Site) (L : ℕ) (hz : ‖z‖ ≤ 1) : ‖waveFactor i L z‖ ≤ 1 := by
  have h : ‖(waveFactor i L z).adjoint * waveFactor i L z‖ =
      ‖waveFactor i L z‖ * ‖waveFactor i L z‖ :=
    ContinuousLinearMap.norm_adjoint_comp_self _
  rw [waveFactor_inner i L hz,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz))] at h
  have he := mul_le_one₀ (sub_le_self (1:ℝ) (by positivity : 0 ≤ ‖z‖^(2*L)))
    (norm_nonneg (restricted i 0 0)) (restricted_norm i 0 0)
  nlinarith only [h,he]

theorem waveFactor_adjoint_norm (i : Site) (L : ℕ) (hz : ‖z‖ ≤ 1) :
    ‖(waveFactor i L z).adjoint‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact waveFactor_norm i L hz

theorem waveColumn_defect (i : Site) (n : ℕ) (z : ℂ) :
    down i n * waveColumn i (n+1) z - z • waveColumn i (n+1) z =
      -(z^(n+1) • restricted i n 0) := by
  rw [waveColumn_down,waveColumn,waveColumn,Finset.sum_range_succ,smul_add,
    smul_smul,← pow_succ',sub_add_cancel_left]

theorem waveFactor_defect (i : Site) (n : ℕ) (z : ℂ) :
    down i n * waveFactor i (n+1) z - z • waveFactor i (n+1) z =
      (Real.sqrt (1-‖z‖^2) : ℂ) • -(z^(n+1) • restricted i n 0) := by
  rw [waveFactor,wave_mul_smul,smul_comm z,← waveColumn_defect]
  refine ContinuousLinearMap.ext fun y => ?_
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_sub]

theorem waveFactor_defect_norm (i : Site) (n : ℕ) (z : ℂ) :
    ‖down i n * waveFactor i (n+1) z - z • waveFactor i (n+1) z‖ ≤
      Real.sqrt (1-‖z‖^2) * ‖z‖^(n+1) := by
  rw [waveFactor_defect]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),norm_neg,norm_smul,norm_pow]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (((restricted i n 0).le_of_opNorm_le
      (restricted_norm i n 0) y).trans_eq (one_mul _)) (by positivity)) (by positivity)

#print axioms waveFactor_inner
#print axioms waveFactor_norm
#print axioms waveFactor_adjoint_norm
#print axioms waveColumn_defect
#print axioms waveFactor_defect
#print axioms waveFactor_defect_norm

end ADM.Quantum.Osgood.Pair
