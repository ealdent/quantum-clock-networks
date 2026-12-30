import TensorFormKernel

/-! # An absolutely summable majorant for the renormalized tensor kernel -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {z y : ℂ} (i : Index) (v w : Fields J)

def entry (z : ℂ) (v w : Fields J) (i : Index) : ℂ :=
  symbol z (K i) * ((amplitude i v * amplitude i w:ℝ):ℂ)

def major (v w : Fields J) (i : Index) :=
  (K i^4 * (amplitude i v)^2 + K i^4 * (amplitude i w)^2)/2

theorem cross_bound : K i^4 * |amplitude i v * amplitude i w| ≤ major v w i := by
  have e : |amplitude i v * amplitude i w| ≤
      ((amplitude i v)^2 + (amplitude i w)^2)/2 := by
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (amplitude i v + amplitude i w)]
    · nlinarith [sq_nonneg (amplitude i v - amplitude i w)]
  unfold major
  convert mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ K i ^ 4) using 1
  ring

theorem entry_bound (hz : 0 ≤ z.re) : ‖entry z v w i‖ ≤ major v w i := by
  rw [entry,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (cross_bound i v w)
  exact mul_le_mul_of_nonneg_right
    ((symbol_bound hz (K_pos i).le).trans (pow_le_pow_right₀ (K_ge_one i) (by decide)))
    (abs_nonneg _)

theorem entry_lip (hz : 0 ≤ z.re) (hy : 0 ≤ y.re) :
    ‖entry z v w i - entry y v w i‖ ≤ ‖z-y‖ * major v w i := by
  rw [entry,entry,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans (mul_le_mul_of_nonneg_right (symbol_lip hz hy (K_pos i).le) (abs_nonneg _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cross_bound i v w) (norm_nonneg _)

theorem major_sum : Summable (major v w) :=
  ((fourth v).add (fourth w)).div_const _

theorem major_bound : ∑' i, major v w i ≤ (control v+control w)/2 := by
  apply (major_sum v w).tsum_le_of_sum_le
  intro S
  simp only [major,← Finset.sum_div,Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (add_le_add (fourth_fin v S) (fourth_fin w S)) (by norm_num)

theorem convergent (hz : 0 ≤ z.re) : Summable (entry z v w) :=
  (major_sum v w).of_norm_bounded (fun j => entry_bound j v w hz)

#print axioms entry_bound
#print axioms entry_lip
#print axioms major_bound
#print axioms convergent

end ADM.Quantum.TensorForm
