import TorusGravitonShift

/-! # A truncated geometric column of neutral pair matrix units -/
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

theorem wave_mul_smul (A B : End) (z : ℂ) : A * (z • B) = z • (A * B) := by
  refine ContinuousLinearMap.ext fun y => ?_
  change A (z • B y) = z • A (B y)
  rw [map_smul]

theorem wave_smul_mul (A B : End) (z : ℂ) : (z • A) * B = z • (A * B) := rfl

theorem wave_smul_zero (z : ℂ) : z • (0:End) = 0 := by
  refine ContinuousLinearMap.ext fun y => ?_
  change z • (0:↥neutral) = 0
  exact smul_zero _

theorem restricted_norm (i : Site) (n m : ℕ) : ‖restricted i n m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  exact (E i n m).le_of_opNorm_le (E_norm _ _ _) y.val

/-- The unnormalised finite geometric column, with the spectator modes left unchanged. -/
def waveColumn (i : Site) (L : ℕ) (z : ℂ) : End :=
  ∑ n ∈ Finset.range L, z^n • restricted i n 0

theorem waveColumn_adjoint (i : Site) (L : ℕ) (z : ℂ) :
    (waveColumn i L z).adjoint = ∑ m ∈ Finset.range L, (conj z)^m • restricted i 0 m := by
  simp only [waveColumn,map_sum,map_smulₛₗ,map_pow,restricted_adjoint]

theorem waveColumn_inner (i : Site) (L : ℕ) (z : ℂ) :
    (waveColumn i L z).adjoint * waveColumn i L z =
    ∑ m ∈ Finset.range L, ((‖z‖^(2*m) : ℝ):ℂ) • restricted i 0 0 := by
  rw [waveColumn_adjoint,waveColumn,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem m hm,wave_smul_mul,wave_mul_smul,
    restricted_mul,if_pos rfl,smul_smul,← mul_pow,Complex.conj_mul',Complex.ofReal_pow,pow_mul]
  intro n _ hn
  rw [wave_smul_mul,wave_mul_smul,restricted_mul,if_neg (Ne.symm hn),wave_smul_zero,wave_smul_zero]

theorem waveColumn_down (i : Site) (n : ℕ) (z : ℂ) :
    down i n * waveColumn i (n+1) z = z • waveColumn i n z := by
  rw [down,waveColumn,waveColumn,Finset.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem (m+1)
    (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hm))),
    wave_mul_smul,restricted_mul,if_pos rfl,smul_smul,pow_succ']
  intro k _ hk
  rw [wave_mul_smul,restricted_mul,if_neg (Ne.symm hk),wave_smul_zero]

#print axioms restricted_norm
#print axioms waveColumn_adjoint
#print axioms waveColumn_inner
#print axioms waveColumn_down

end ADM.Quantum.Osgood.Pair
