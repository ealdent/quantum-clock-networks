import Formal.ClockInterveneEvidenceFinite

/-! A finite Lorentzian sum bound without improper integrals. Compare on each unit interval with the increment of a bounded increasing function. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
def fall (r x : ℝ) := x / (r + |x|)

def penalty (r x : ℝ) := 1 + x^2/r^2

theorem positive_penalty (r x : ℝ) : 0 < penalty r x :=
  add_pos_of_pos_of_nonneg one_pos (by positivity)

theorem far {r x : ℝ} (h : 0 < r) :
    r * ((r+x+1/2)*(r+x-1/2)) ≤ 2*r*(r^2+x^2) := by
  nlinarith [mul_nonneg h.le (sq_nonneg (r-x))]

theorem near {r x : ℝ} (h : 1/2 ≤ r) (p : 0 ≤ x) (u : x ≤ 1/2) :
    r * ((r+x+1/2)*(r-(x-1/2))) ≤ 2*(r^2+x^2)*(r+1/2-2*x^2) := by
  have a : 0 ≤ 1-4*x^2 := by nlinarith
  have b : 0 ≤ r := by linarith
  have f := mul_nonneg (mul_nonneg b (show 0 ≤ r^2-1/4 by nlinarith)) a
  have g := mul_nonneg (mul_nonneg b (sq_nonneg x)) (show 0 ≤ (r-1/2)^2 + 1/4 by positivity)
  linarith only [f,g,mul_nonneg (sq_nonneg x) a]

theorem increment_pos {r x : ℝ} (h : 1/2 ≤ r) (hx : 0 ≤ x) :
    (penalty r x)⁻¹ ≤ 2*r * (fall r (x+1/2)-fall r (x-1/2)) := by
  have p : 0 < r := by linarith
  have e : (penalty r x)⁻¹ = r * (r / (r^2+x^2)) := by
    unfold penalty
    rw [one_add_div (pow_ne_zero 2 p.ne'),inv_div]
    ring
  rw [e,mul_comm 2 r,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ p.le
  unfold fall
  rw [abs_of_nonneg (show 0 ≤ x+1/2 by positivity)]
  have v : 0 < r+(x+1/2) := by positivity
  have m : 0 < r^2+x^2 := by positivity
  rcases le_total (1/2) x with y|y
  · rw [abs_of_nonneg (sub_nonneg.mpr y)]
    have g : 0 < r+(x-1/2) := by linarith
    rw [div_sub_div _ _ v.ne' g.ne',← mul_div_assoc,div_le_div_iff₀ m (mul_pos v g)]
    linarith only [far (x := x) p]
  · rw [abs_of_nonpos (sub_nonpos.mpr y)]
    have g : 0 < r+ -(x-1/2) := by linarith
    rw [div_sub_div _ _ v.ne' g.ne',← mul_div_assoc,div_le_div_iff₀ m (mul_pos v g)]
    linarith only [near h hx y]

theorem increment {r : ℝ} (h : 1/2 ≤ r) (x : ℝ) :
    (penalty r x)⁻¹ ≤ 2*r * (fall r (x+1/2)-fall r (x-1/2)) := by
  rcases le_total 0 x with y|y
  · exact increment_pos h y
  have a := increment_pos h (neg_nonneg.mpr y)
  have odd (z : ℝ) : fall r (-z) = -fall r z := by simp [fall,neg_div]
  rw [show -x+1/2 = -(x-1/2) by ring,show -x-1/2 = -(x+1/2) by ring,
    odd,odd,neg_sub_neg,penalty,neg_sq] at a
  exact a

theorem bounded_fall {r : ℝ} (p : 0 < r) (x : ℝ) : |fall r x| ≤ 1 := by
  rw [fall,abs_div,abs_of_pos (show 0 < r + |x| by positivity)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left p.le)

theorem lattice {r : ℝ} (h : 1/2 ≤ r) (z : ℝ) (n : ℕ) :
    ∑ i : Fin n, (penalty r (i.val-z))⁻¹ ≤ 4*r := by
  have p : 0 < r := by linarith
  let f := fun k : ℕ => fall r (k-z-1/2)
  have g : ∑ i ∈ range n, (penalty r (i-z))⁻¹ ≤ 2*r * (f n - f 0) := by
    rw [← sum_range_sub f,mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only [f]
    rw [Nat.cast_succ,show (i:ℝ)+1-z-1/2 = i-z+1/2 by ring]
    exact increment h _
  rw [← Fin.sum_univ_eq_sum_range (fun i => (penalty r (i-z))⁻¹)] at g
  refine g.trans ?_
  have e : f n - f 0 ≤ 2 := by
    unfold f
    linarith [(abs_le.mp (bounded_fall p (n-z-1/2))).2,
      (abs_le.mp (bounded_fall p ((0:ℕ)-z-1/2))).1]
  linarith [mul_le_mul_of_nonneg_left e p.le]

end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
