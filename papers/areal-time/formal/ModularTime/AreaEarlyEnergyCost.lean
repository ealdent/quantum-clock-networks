import ModularTime.AreaEarlyAggregate

/-! Control the normalized energy t² times the instantaneous
ground-subtracted Hamiltonian by the first transported moment. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology Cov WKB
set_option maxHeartbeats 1300000

def productAt (t : ℝ) (n : ℕ) := ((n:ℝ)+1)*t
def scaleCost (t : ℝ) (n : ℕ) := t*frequency (productAt t n)/2
def fee (t : ℝ) (V : Family) (n : ℕ) :=
  ((n:ℝ)+1)*(moment transported (productAt t n)).loss (V n)
def energyCell (t : ℝ) (V : Family) (n : ℕ) :=
  scaleCost t n*(instantaneous 1 (productAt t n)).loss (V n)
def scaledEnergy (t : ℝ) (V : Family) := ∑' n, energyCell t V n
def allowance (t : ℝ) := surface t+t*frequency t
def vacuumCell (t : ℝ) (n : ℕ) := t*density (productAt t n)
def fluctuation (t : ℝ) (n : ℕ) :=
  let c := transported.excess (productAt t n)
  (scaleCost t n)^2*c*(c+4)/((n:ℝ)+1)

variable {t x : ℝ} {V : Family}

theorem product_pos (ht : 0 < t) (n : ℕ) : 0 < productAt t n := by
  unfold productAt
  positivity

theorem cost_pos (ht : 0 < t) (n : ℕ) : 0 < scaleCost t n :=
  div_pos (mul_pos ht (mul_pos (product_pos ht n) (rate_pos _ _))) (by norm_num)

theorem fee_nonneg (ht : 0 < t) (hv : ∀ n, (V n).phys) (n : ℕ) : 0 ≤ fee t V n :=
  mul_nonneg (by positivity) (nonneg (transported_ground (product_pos ht n)) (hv n))

theorem allowance_pos (ht : 0 < t) : 0 < allowance t :=
  add_pos_of_nonneg_of_pos (mul_nonneg ht.le (density_nonneg ht))
    (mul_pos ht (mul_pos ht (rate_pos _ _)))

theorem rate_anti (ht : 0 < t) (hx : t ≤ x) : rate 1 x ≤ rate 1 t := by
  rw [rate_width,rate_width]
  exact Shared.width_mono (by have := ht.trans_le hx;positivity)
    (one_div_le_one_div_of_le (by positivity) (by gcongr))

theorem allowance_dominates (ht : 0 < t) (n : ℕ) :
    scaleCost t n*(transported.excess (productAt t n)+2) ≤ allowance t*((n:ℝ)+1) := by
  have hx : t ≤ productAt t n := le_mul_of_one_le_left ht.le (by simp)
  have hr := rate_anti ht hx
  have hg := gap_decreases (mem_Ioi.mpr ht) (mem_Ioi.mpr (product_pos ht n)) hx
  have hq := mul_le_mul hr (add_le_add_right hg 2)
    (add_nonneg (transported.nonnegative (product_pos ht n)) (by norm_num)) (rate_pos _ _).le
  unfold scaleCost allowance surface density frequency
  have h := mul_le_mul_of_nonneg_left hq (mul_nonneg ht.le (product_pos ht n).le)
  unfold productAt at *
  linarith only [h]

theorem vacuum_cell (t : ℝ) (n : ℕ) :
    vacuumCell t n = scaleCost t n*transported.excess (productAt t n) := by
  unfold vacuumCell density scaleCost frequency
  ring

theorem cell_change (ht : 0 < t) (hv : ∀ n, (V n).phys) (n : ℕ) :
    |energyCell t V n-vacuumCell t n| ≤
      allowance t*fee t V n+√(fluctuation t n)*√(fee t V n) := by
  have ha := transported_ground (product_pos ht n)
  have h := fluctuation_bound ha (instantaneous_ground 1 (productAt t n)) (hv n)
  have he : (moment transported (productAt t n)).loss (instantaneous 1 (productAt t n)) =
      transported.excess (productAt t n) := by
    rw [← instantaneous_cost,loss,Cov.symm];rfl
  rw [he] at h
  rw [vacuum_cell]
  exact charge_angular (transported.nonnegative (product_pos ht n)) (nonneg ha (hv n))
    (cost_pos ht n) (by positivity) (allowance_dominates ht n) h

end ModularTime.Gowdy.Early
