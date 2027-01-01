import ClockFlow.LogConvex

/-! A uniform comparison of two ordered attenuation probabilities
forces a small commutator. The exact case requires only one inequality. -/
noncomputable section
namespace ClockFlow.Balance
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B J L K : E →L[ℝ] E} {x : E} {t δ : ℝ}
variable [CompleteSpace E]

def price (δ t : ℝ) := (2*log (1+t)+δ*t^2/2)/t

theorem tangent {f g : ℝ → ℝ} (p : ∀ x, HasDerivAt f (g x) x) (m : Monotone g) (t : ℝ) :
    g 0*t ≤ f t-f 0 := by
  have c := continuous_iff_continuousAt.mpr fun x => (p x).continuousAt
  rcases lt_trichotomy 0 t with h|h|h
  · obtain ⟨s,⟨r,_⟩,k⟩ := exists_hasDerivAt_eq_slope f g h c.continuousOn (fun x _ => p x)
    rw [sub_zero] at k
    exact (le_div_iff₀ h).mp ((m r.le).trans_eq k)
  · simp [← h]
  obtain ⟨s,⟨_,r⟩,k⟩ := exists_hasDerivAt_eq_slope f g h c.continuousOn (fun x _ => p x)
  have u := (div_le_iff₀ (sub_pos.mpr h)).mp (k.symm.le.trans (m r.le))
  linarith

variable (e : Energy B L K) (p : Dominates L K δ)
include e

theorem upper (h : x ≠ 0) (δ t : ℝ) :
    bend L δ x t-bend L δ x 0 ≤ 2*log (1+|t|)+δ*t^2/2 := by
  have n := norm_pos_iff.mpr h
  have u := log_le_log (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (live h L t)))
    (pow_le_pow_left₀ (norm_nonneg _) (e.growth x t) 2)
  rw [log_pow,log_pow,log_mul (by positivity) n.ne'] at u
  rw [bend,bend,start,log_pow,log_pow]
  norm_num at u ⊢
  linarith

include p

theorem numerical (x : E) (ht : 0 < t) :
    |first L x| ≤ price δ t * ‖x‖^2 := by
  by_cases q : x = 0
  · simp [q,first]
  have m (s : ℝ) := (tangent (dx q L δ) (convexity e p q) s).trans (upper e q δ s)
  have a := m t
  have b := m (-t)
  rw [abs_neg,neg_sq] at b
  have k : |slope L δ x 0| ≤ price δ t := by
    rw [price,le_div_iff₀ ht,← abs_of_pos ht,← abs_mul]
    rw [abs_of_pos ht,abs_le]
    rw [abs_of_pos ht] at a b
    constructor <;> linarith
  simpa [slope,start,abs_div,abs_of_nonneg (sq_nonneg ‖x‖),
    div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr q))] using k

end ClockFlow.Balance
