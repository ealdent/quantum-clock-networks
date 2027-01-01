import ShearSeries
import ShearGeometry

/-! # A common, non-decaying shift for the entire diagonal sequence -/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace Wheeler HJ Filter MeasureTheory
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

variable (K : Frequencies)

def sectionSum (n : ℕ) : R :=
  ∑ j ∈ Finset.range n, (gain j (K.seq j))⁻¹ • mode (K.seq j)

theorem section_eval (n : ℕ) (x : Point) :
    eval x (sectionSum K n) = ∑ j ∈ Finset.range n, signal K j (x 0) := by
  simp only [sectionSum,map_sum,map_smul,smul_eq_mul,mode_eval,signal]

theorem section_exact (i n : ℕ) (hin : i < n) :
    coef (sectionSum K n) (K.seq i) = (gain i (K.seq i))⁻¹ := by
  rw [coef,sectionSum,Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hin)]
  · rw [mul_smul_comm,map_smul,smul_eq_mul,mode_square_avg (K.pos i)]
    ring
  · intro j _ hj
    rw [mul_smul_comm,map_smul,mode_cross_avg (K.incr.injective.ne hj.symm),smul_zero]

theorem avg_estimate {f : R} {ε : ℝ} (h : ∀ x, |eval x f| < ε) : |avg f| ≤ ε := by
  have hl := avg_pos (ε • (1:R) + f) (fun x => by
    rw [map_add,map_smul,smul_eq_mul,map_one,mul_one]
    linarith [(abs_lt.mp (h x)).1])
  have hr := avg_pos (ε • (1:R) - f) (fun x => by
    rw [map_sub,map_smul,smul_eq_mul,map_one,mul_one]
    exact sub_pos.mpr (abs_lt.mp (h x)).2)
  rw [map_add,map_smul,smul_eq_mul,avg_one,mul_one] at hl
  rw [map_sub,map_smul,smul_eq_mul,avg_one,mul_one] at hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sparse_coef (j : ℕ) :
    coef (slope (sparse K)) (K.seq j) = (gain j (K.seq j))⁻¹ := by
  have h : ∀ ε : ℝ, 0 < ε →
      |coef (slope (sparse K)) (K.seq j) - (gain j (K.seq j))⁻¹| ≤ 2*ε := by
    intro ε he
    obtain ⟨n,hjn,hn⟩ := ((eventually_gt_atTop j).and
      (Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum_nat geometric (signal_bound K))
        ε he)).exists
    have e := avg_estimate (f:=mode (K.seq j) * (slope (sparse K) - sectionSum K n))
      (ε:=ε) (fun x => by
        rw [map_mul,map_sub,abs_mul,mode_eval,slope_sum,section_eval]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
          (by simpa only [Real.dist_eq] using hn (x 0)))
    rw [← section_exact K j n hjn,coef,coef,← mul_sub,← map_sub,← mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left e (by norm_num)
  by_contra ne
  have e := abs_pos.mpr (sub_ne_zero.mpr ne)
  linarith [h (|coef (slope (sparse K)) (K.seq j) - (gain j (K.seq j))⁻¹| / 4)
    (by positivity)]

theorem read_shift (j : ℕ) (s : ℝ) (z : Q) :
    read K j (pull (sparse K) s z) = read K j z + s := by
  have he : coef (sample (pull (sparse K) s z)) (K.seq j) =
      coef (sample z) (K.seq j) + s * coef (slope (sparse K)) (K.seq j) := by
    rw [coef,coef,coef,sample_shift]
    ring
  have hp : gain j (K.seq j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (K.pos j).ne')
  rw [read,read,he,sparse_coef]
  field_simp

#print axioms section_exact
#print axioms avg_estimate
#print axioms sparse_coef
#print axioms read_shift
end ADM.Quantum.Shear
