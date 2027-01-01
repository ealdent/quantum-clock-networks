import ModularTime.AreaFreeEnds
import ModularTime.AreaWindowSlopes

/-! Select the scale in the sharp endpoint inequality using only
continuity. The normalization and energy at this scale agree with
the specified budgets, and the height is within one of 2t. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set
set_option maxHeartbeats 1600000
variable {k t : ℝ}

theorem sinh_ge (hk : 0 ≤ k) : k ≤ sinh k := by
  have h := increasing (convex_Icc 0 k)
    (f:=fun x => sinh x-x) (g:=fun x => cosh x-1)
    (fun x _ => (hasDerivAt_sinh x).fun_sub (hasDerivAt_id' x))
    (fun x _ => sub_nonneg.mpr (one_le_cosh x))
  have i := h (left_mem_Icc.mpr hk) (right_mem_Icc.mpr hk) hk
  simpa only [sinh_zero,sub_zero,sub_nonneg] using i

def freeMass (k : ℝ) := (sinh k*cosh k+k)/(2*k)
def height (k : ℝ) := cosh k^2/freeMass k

theorem freeMass_ge (hk : 0 < k) : 1 ≤ freeMass k := by
  have h := (sinh_ge hk.le).trans
    (le_mul_of_one_le_right (sinh_nonneg_iff.mpr hk.le) (one_le_cosh k))
  rw [freeMass,le_div_iff₀ (by positivity)]
  linarith only [h]

def balanceLaw (k t : ℝ) := k^2*(freeMass k-1)=t^2*freeMass k

theorem parameter (ht : 0 < t) : ∃ k > 0, balanceLaw k t := by
  let F (k : ℝ) := k^2*(freeMass k-1)-t^2*freeMass k
  let K := 2*t+2
  have hi : t ≤ K := by unfold K; linarith
  have hj : 2 ≤ K := by unfold K; linarith
  have hp := ht.trans_le hi
  have hc : ContinuousOn F (Icc t K) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have h := ht.trans_le hx.1
    unfold F freeMass
    fun_prop (disch := positivity)
  have h0 : F t ≤ 0 := by unfold F; linarith only [sq_nonneg t]
  have h1 : 2 ≤ cosh K := by
    have hh := hj.trans (sinh_ge hp.le)
    exact hh.trans (sinh_lt_cosh _).le
  have h2 : 3/2 ≤ freeMass K := by
    rw [freeMass,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul (sinh_ge hp.le) h1 (by norm_num) (sinh_nonneg_iff.mpr hp.le)]
  have h3 : 4*t^2 ≤ K^2 := by unfold K; linarith only [ht]
  have he : 0 ≤ F K := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ freeMass K-1 by linarith only [h2]),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg t),sq_nonneg t]
  obtain ⟨k,hk,eq⟩ := intermediate_value_Icc hi hc (show 0 ∈ Icc (F t) (F K) from ⟨h0,he⟩)
  exact ⟨k,ht.trans_le hk.1,sub_eq_zero.mp eq⟩

theorem freeSlope_pos (hk : 0 < k) : 0 < freeSlope k 1 := by
  rw [freeSlope,mul_one]
  exact div_pos (mul_pos hk (sinh_pos_iff.mpr hk)) (cosh_pos _)

theorem height_eq (hk : 0 < k) (h : balanceLaw k t) :
    height k = (t^2+k^2)/freeSlope k 1 := by
  have hm := zero_lt_one.trans_le (freeMass_ge hk)
  have hf := freeSlope_pos hk
  rw [height,div_eq_div_iff hm.ne' hf.ne']
  have ha : cosh k^2*freeSlope k 1 = k*sinh k*cosh k := by
    have hh := cosh_pos k
    rw [freeSlope,mul_one]
    field_simp
  have hb : 2*k*freeMass k = sinh k*cosh k+k := by
    rw [freeMass,mul_div_cancel₀ _ (by positivity)]
  rw [ha]
  unfold balanceLaw at h
  linarith only [congrArg (k*·) hb,h]

theorem height_estimate (hk : 0 < k) (ht : 0 < t) (h : balanceLaw k t) :
    2*t ≤ height k ∧ height k ≤ 1+2*t := by
  have hm := freeMass_ge hk
  have hp := zero_lt_one.trans_le hm
  constructor
  · rw [height_eq hk h,le_div_iff₀ (freeSlope_pos hk)]
    have hw : freeSlope k 1 ≤ k := by
      rw [freeSlope,mul_one,div_le_iff₀ (cosh_pos _)]
      exact (mul_lt_mul_of_pos_left (sinh_lt_cosh _) hk).le
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*t by positivity),sq_nonneg (k-t)]
  have h0 : 2*k*freeMass k = sinh k*cosh k+k := by
    rw [freeMass,mul_div_cancel₀ _ (by positivity)]
  have h1 : (2*t*freeMass k)^2 = (sinh k*cosh k)^2-k^2 := by
    unfold balanceLaw at h
    rw [show sinh k*cosh k = 2*k*freeMass k-k by linarith only [h0]]
    linarith only [congrArg (freeMass k*·) h]
  have h2 : (sinh k^2)^2 ≤ (2*t*freeMass k)^2 := by
    rw [h1,mul_pow,cosh_sq]
    linarith only [pow_le_pow_left₀ hk.le (sinh_ge hk.le) 2]
  rw [height,div_le_iff₀ hp,cosh_sq]
  have h3 : sinh k^2 ≤ 2*t*freeMass k :=
    (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp h2
  linarith only [h3,hm]

end ModularTime.Gowdy.Window
