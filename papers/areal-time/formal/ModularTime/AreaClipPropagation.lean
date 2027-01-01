import ModularTime.AreaClipFrequency

/-! A quantitative obstruction from finitely many delays. At a large shift
use the data, and at a high difference order use the concentration estimate. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Cutoff
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {k : ℕ} {a e : ℝ} {v : ℕ → ℕ → ℝ}

private theorem far (hr : ∀ l j, v (l+1) j ≤ v l j+v l (j+1))
    (hs : ∀ j, k ≤ j → j ≤ 2*k → v 0 j ≤ e) (l j : ℕ)
    (hj : k ≤ j) (hb : l+j ≤ 2*k) : v l j ≤ 2^l*e := by
  induction l generalizing j with
  | zero => simpa only [pow_zero,one_mul] using hs j hj (by omega)
  | succ l ih =>
    rw [pow_succ]
    linarith only [hr l j,ih j hj (by omega),ih (j+1) (by omega) (by omega)]

theorem propagate (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : ∀ l j, v l j ≤ v (l+1) j+v l (j+1))
    (hr : ∀ l j, v (l+1) j ≤ v l j+v l (j+1))
    (hs : ∀ j, k ≤ j → j ≤ 2*k → v 0 j ≤ e)
    (hb : ∀ l j, v l j ≤ (1/4)^l+2^l*a) :
    v 0 0 ≤ 1/4+9^k*(a+e) := by
  have aux (d l j : ℕ) (hd : l+j+d=2*k) :
      v l j ≤ 2^d*(1/4)^(k+1)+3^d*2^l*(a+e) := by
    induction d generalizing l j with
    | zero =>
      simp only [pow_zero,one_mul]
      by_cases hj : k ≤ j
      · have hu := far hr hs l j hj (by omega)
        exact hu.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha)
          (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
      exact (hb l j).trans (add_le_add
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) (by positivity)))
    | succ d ih =>
      have hl := ih (l+1) j (by omega)
      have hj := ih l (j+1) (by omega)
      rw [pow_succ 2] at hl
      rw [pow_succ 2,pow_succ 3]
      linarith only [h l j,hl,hj]
  have hu := aux (2*k) 0 0 (by omega)
  rw [pow_mul,pow_mul,pow_zero,mul_one,pow_succ (1/4:ℝ) k,← mul_assoc,← mul_pow] at hu
  norm_num at hu
  exact hu

end ModularTime.Gowdy.HistoryReader.Cutoff
