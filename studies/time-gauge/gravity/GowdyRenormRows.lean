import GowdyRenormForm
import GowdyUVContinuity

/-!
# Row identities and estimates uniform away from zero area

The real and imaginary parts of X and R multiply Q and P respectively.
The small quantity is the anti-linear coefficient of the scaled transfer.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open UV (Step scaled)
set_option maxHeartbeats 870000

def X (M : Step) : ℂ := ⟨M.a,M.b⟩
def R (M : Step) : ℂ := ⟨M.c,M.d⟩

theorem X_sq (M : Step) : ‖X M‖^2 = M.position := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [X,Step.position,sq]

theorem X_beta (M : Step) :
    2 * (X M * star M.beta).re = M.position - M.det ∧
    2 * (X M * star M.beta).im = -(M.a*M.c+M.b*M.d) := by
  simp only [X,Step.beta,Step.det,Step.position,Complex.star_def,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  constructor <;> ring

theorem X_R (M : Step) : X M ^ 2 + R M ^ 2 = 4 * M.beta * star M.alpha := by
  apply Complex.ext <;>
    simp [X,R,Step.beta,Step.alpha,sq,Complex.mul_re,Complex.mul_im] <;> ring

def B (r : ℝ) := 1 / (8 * r^2)
def S (r : ℝ) := 1 + 2 * B r

theorem B_nonneg (r : ℝ) : 0 ≤ B r := by unfold B; positivity
theorem S_one (r : ℝ) : 1 ≤ S r := by unfold S; linarith [B_nonneg r]
theorem S_pos (r : ℝ) : 0 < S r := zero_lt_one.trans_le (S_one r)

variable {k s t r : ℝ}

theorem beta_uniform (hk : 0 < k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    ‖(scaled k s t).beta‖ ≤ B r / k^2 := by
  apply (UV.beta_uniform hk hr hs ht).trans_eq
  unfold B UV.excess
  field_simp
  ring

theorem X_uniform_sq (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    ‖X (scaled k s t)‖ ^ 2 ≤ S r := by
  have hp := zero_lt_one.trans_le hk
  rw [X_sq]
  apply (UV.rows_upper hp (hr.trans_le hs) (hr.trans_le ht)).1.trans
  unfold S
  refine add_le_add le_rfl ?_
  rw [show 2*B r = 1/(4*1^2*r^2) by unfold B; field_simp; ring]
  unfold UV.excess
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  exact le_min hs ht

theorem X_uniform (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    ‖X (scaled k s t)‖ ≤ S r := by
  nlinarith only [X_uniform_sq hk hr hs ht,S_one r,sq_nonneg (‖X (scaled k s t)‖-1)]

theorem alpha_uniform (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    ‖(scaled k s t).alpha‖ ≤ S r := by
  have hp := zero_lt_one.trans_le hk
  have he := (scaled k s t).canonical_relation
  rw [UV.scaled_det hp (hr.trans_le hs) (hr.trans_le ht)] at he
  have hb := (beta_uniform hp hr hs ht).trans (div_le_self (B_nonneg r) (one_le_pow₀ hk))
  have ha : ‖(scaled k s t).alpha‖ ≤ 1 + ‖(scaled k s t).beta‖ := by
    nlinarith [norm_nonneg (scaled k s t).alpha, norm_nonneg (scaled k s t).beta]
  unfold S
  linarith [B_nonneg r]

theorem X_beta_bound (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    ‖X (scaled k s t) * star (scaled k s t).beta‖ ≤ S r * B r / k^2 := by
  rw [norm_mul,norm_star,mul_div_assoc]
  exact mul_le_mul (X_uniform hk hr hs ht) (beta_uniform (zero_lt_one.trans_le hk) hr hs ht)
    (norm_nonneg _) (S_pos r).le

#print axioms X_sq
#print axioms X_beta
#print axioms X_R
#print axioms B_nonneg
#print axioms S_one
#print axioms S_pos
#print axioms beta_uniform
#print axioms X_uniform_sq
#print axioms X_uniform
#print axioms alpha_uniform
#print axioms X_beta_bound
end ADM.Gowdy.Renorm
