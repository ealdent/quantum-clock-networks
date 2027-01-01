import ModularTime.AreaPhaseCosine

/-! A difference uncertainty bound for samples with arbitrary conditional norms.
There is an extra zero sample at each end, and the time of v (i+1) is h*i. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ} {v : ℕ → E}

def mass (n : ℕ) (v : ℕ → E) := ∑ i ∈ range n, ‖v (i+1)‖^2
def difference (n : ℕ) (v : ℕ → E) := ∑ i ∈ range (n+1), ‖v (i+1) - v i‖^2
def loss (n : ℕ) (h y : ℝ) (v : ℕ → E) :=
  ∑ i ∈ range n, (y-h*i)^2 * ‖v (i+1)‖^2

theorem one_link (z : ℝ) (u v : E) :
    (2*z-2*z^2)*‖u‖^2 + (-2*z-2*z^2)*‖v‖^2 ≤ ‖u-v‖^2 := by
  have ht := sq_le_sq.mpr ((abs_norm_sub_norm_le u v).trans (le_abs_self _))
  linarith only [ht,sq_nonneg (‖u‖-‖v‖-z*(‖u‖+‖v‖)),sq_nonneg (z*(‖u‖-‖v‖))]

theorem test_difference (h y r : ℝ) (h0 : v 0 = 0) (hn : v (n+1) = 0) :
    2*r*h*mass n v - r^2*(4*loss n h y v + h^2*mass n v) ≤ difference n v := by
  let z := fun i : ℕ => r*(y-h*i+h/2)
  let f := fun i : ℕ => (2*z i-2*(z i)^2)*‖v (i+1)‖^2
  let g := fun i : ℕ => (-2*z i-2*(z i)^2)*‖v i‖^2
  have h1 : (∑ i ∈ range (n+1), (f i+g i)) ≤ difference n v :=
    sum_le_sum (fun i _ => one_link (z i) (v (i+1)) (v i))
  have hf : f n = 0 := by simp [f,hn]
  have hg : g 0 = 0 := by simp [g,h0]
  rw [sum_add_distrib,sum_range_succ f,sum_range_succ' g,hf,hg,
    add_zero,add_zero,← sum_add_distrib] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [mass,loss,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  dsimp [f,g,z]
  push_cast
  ring

variable {I : Type*} [Fintype I] {w : I → ℕ → E}

theorem all_outcomes (h r : ℝ) (y : I → ℝ)
    (h0 : ∀ j, w j 0 = 0) (hn : ∀ j, w j (n+1) = 0) :
    2*r*h*(∑ j, mass n (w j)) -
    r^2*(4*(∑ j, loss n h (y j) (w j)) + h^2*(∑ j, mass n (w j))) ≤
      ∑ j, difference n (w j) := by
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_le_sum (fun j _ => test_difference h (y j) r (h0 j) (hn j))

theorem quadratic_test {a b c : ℝ} (hc : 0 < c)
    (h : ∀ r : ℝ, 2*r*a-r^2*c ≤ b) : a^2 ≤ b*c := by
  have ht := h (a/c)
  field_simp at ht
  linarith only [ht]

theorem uncertainty {h : ℝ} (y : I → ℝ) (hh : 0 < h)
    (h0 : ∀ j, w j 0 = 0) (hn : ∀ j, w j (n+1) = 0)
    (hm : 0 < ∑ j, mass n (w j)) :
    (h*(∑ j, mass n (w j)))^2 ≤ (∑ j, difference n (w j)) *
      (4*(∑ j, loss n h (y j) (w j)) + h^2*(∑ j, mass n (w j))) := by
  have hl : 0 ≤ ∑ j, loss n h (y j) (w j) :=
    sum_nonneg fun j _ => sum_nonneg fun i _ => by positivity
  apply quadratic_test (by positivity)
  intro r
  rw [← mul_assoc (2*r) h]
  exact all_outcomes _ _ _ h0 hn

end ModularTime.Gowdy.HistoryReader.Date
