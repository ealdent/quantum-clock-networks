import TensorSlope

/-! # One fixed cut and a quantitative separation bound -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow Read Set
set_option maxHeartbeats 850000

variable {c k T L δ : ℝ}

def Calibrated (c k T L : ℝ) : Prop :=
  0 < L ∧ ∀ s ∈ Icc 0 (Real.log T), L ≤ sensitivity c k s

theorem calibration (hk : 0 < k) (ht : 1 ≤ T) (c : ℝ) :
    ∃ L, Calibrated c k T L := by
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (Real.log_nonneg ht))
    (sensitivity_continuous hk c).continuousOn
  exact ⟨_,sensitivity_pos hk c s,fun _ h => hs h⟩

theorem signal_bound (hk : 0 < k) (hL : Calibrated c k T L)
    {x y : ℝ} (hx : x ∈ Icc 0 (Real.log T)) (hy : y ∈ Icc 0 (Real.log T)) :
    L * |x-y| ≤ |signal c k x - signal c k y| := by
  have hd : Differentiable ℝ (signal c k) :=
    fun s => (signal_deriv hk c s).differentiableAt
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.log T) (hab : a < b) :
      L * |b-a| ≤ |signal c k b - signal c k a| := by
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope (signal c k) hab hd.continuous.continuousOn
      hd.differentiableOn
    rw [(signal_deriv hk c s).deriv, eq_div_iff (sub_pos.mpr hab).ne'] at he
    rw [← he,abs_mul,abs_neg,abs_of_pos (sensitivity_pos hk c s)]
    exact mul_le_mul_of_nonneg_right (hL.2 s ⟨ha.trans hs.1.le,hs.2.le.trans hb⟩) (abs_nonneg _)
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm (signal c k x)]
    exact aux x y hx.1 hy.2 h
  · simp [h]
  · exact aux y x hy.1 hx.2 h

theorem tail_bound (hc : c ≠ 0) (hk : 0 < k) (hL : Calibrated c k T L)
    {V W : ℝ} (hV : V ∈ Icc 1 T) (hW : W ∈ Icc 1 T) :
    L * |Real.log V - Real.log W| ≤
      |tail (slice (tensor c k (datum c)) V) 1 - tail (slice (tensor c k (datum c)) W) 1| := by
  have pos {x : ℝ} (hx : x ∈ Icc 1 T) := zero_lt_one.trans_le hx.1
  have hr {x : ℝ} (hx : x ∈ Icc 1 T) : Real.log x ∈ Icc 0 (Real.log T) :=
    ⟨Real.log_nonneg hx.1,Real.log_le_log (pos hx) hx.2⟩
  rw [← signal_eq hc hk (pos hV),← signal_eq hc hk (pos hW)]
  exact signal_bound hk hL (hr hV) (hr hW)

def single {e : ℚ} (he : 0 < e) : Test := ⟨{1},e,he⟩
def doubled {e : ℚ} (he : 0 < e) : Test := single (show 0 < 2*e by positivity)

theorem resolves (hc : c ≠ 0) (hk : 0 < k) (hL : Calibrated c k T L)
    {e : ℚ} (he : 0 < e) (he' : (e:ℝ) < L*δ/8) :
    (doubled he).Resolves (tensor c k (datum c)) (Icc 1 T) (δ/2) := by
  intro V hV W hW h
  refine ⟨1,Finset.mem_singleton_self _,?_⟩
  simp only [doubled,single,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
  exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_left h hL.1.le])
    (tail_bound hc hk hL hV hW)

#print axioms calibration
#print axioms signal_bound
#print axioms tail_bound
#print axioms resolves
end ADM.Cone.Volume.WKB
