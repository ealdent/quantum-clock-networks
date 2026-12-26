import ClockFlow.ReadingCost

/-! Binary relative entropy and the two different prices of writing
a message reversibly. All probabilities in the comparison are interior. -/
noncomputable section
namespace ClockFlow.Signal
open Real Set Finset
variable {p q r u v a b C L G H : ℝ}

def score (p : ℝ) := log p-log (1-p)
def info (p q : ℝ) := p*(log p-log q)+(1-p)*(log (1-p)-log (1-q))

theorem tangent (p q r : ℝ) : info p r =
    info p q + info q r + (p-q)*(score q-score r) := by
  unfold info score
  ring

theorem nonneg (x : p ∈ Ioo (0:ℝ) 1) (y : q ∈ Ioo (0:ℝ) 1) :
    0 ≤ info p q := by
  have f {a b : ℝ} (l : 0<a) (r : 0<b) : a-b ≤ a*(log a-log b) := by
    have k := log_le_sub_one_of_pos (div_pos r l)
    rw [log_div r.ne' l.ne'] at k
    have t := mul_le_mul_of_nonneg_left k l.le
    rw [mul_sub a (b/a),mul_div_cancel₀ _ l.ne'] at t
    linarith
  unfold info
  linarith [f x.1 y.1,f (sub_pos.mpr x.2) (sub_pos.mpr y.2)]

theorem order (x : p ∈ Ioo (0:ℝ) 1) (y : q ∈ Ioo (0:ℝ) 1) (l : p ≤ q) :
    score p ≤ score q :=
  sub_le_sub (log_le_log x.1 l) (log_le_log (sub_pos.mpr y.2) (by linarith))

theorem expand (x : p ∈ Ioo (0:ℝ) 1) (y : q ∈ Ioo (0:ℝ) 1)
    (z : r ∈ Ioo (0:ℝ) 1) (l : p ≤ q) (m : q ≤ r) :
    info p q ≤ info p r ∧ info q r ≤ info p r ∧
    info r q ≤ info r p ∧ info q p ≤ info r p := by
  have i := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr (order y z m))
  have j := mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr (order x y l))
  rw [tangent p q r,tangent r q p]
  exact ⟨by linarith [nonneg y z],by linarith [nonneg x y],
    by linarith [nonneg y x],by linarith [nonneg z y]⟩

theorem outward (h : 0<q) (k : u<1) (i : q ≤ r) (j : r ≤ v) (l : v ≤ u) :
    info v r ≤ info u q ∧ info r v ≤ info q u := by
  have x : q ∈ Ioo (0:ℝ) 1 := ⟨h,by linarith⟩
  have y : r ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have z : v ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have w : u ∈ Ioo (0:ℝ) 1 := ⟨by linarith,k⟩
  obtain ⟨p,_,_,a⟩ := expand x z w (i.trans j) l
  obtain ⟨_,c,d,_⟩ := expand x y z i j
  exact ⟨d.trans a,c.trans p⟩

end ClockFlow.Signal
