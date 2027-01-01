import GowdyVolumeUVShortProduct

/-! # Harmonic growth at the reciprocal short-time cutoff

The integer cutoff keeps the evolution time within the product estimate.
The harmonic sum differs from the logarithmic scale by at most one.
All limits use the punctured neighborhood on both sides of zero.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def cutIndex (h : ℝ) : ℕ := ⌊1/|h|⌋₊

def scaleLog (h : ℝ) : ℝ := Real.log (1/|h|)

private theorem reciprocal_top :
    Tendsto (fun h : ℝ => 1/|h|) (𝓝[≠] 0) atTop := by
  simp only [one_div]
  exact tendsto_inv_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero

theorem cutIndex_eventually :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, 0 < cutIndex h ∧ |h| ≤ 1/(cutIndex h : ℝ) ∧
      1/(cutIndex h : ℝ) ≤ 2*|h| := by
  filter_upwards [reciprocal_top.eventually (eventually_ge_atTop 1),
    eventually_mem_nhdsWithin] with h he hne
  have hp : 0 < |h| := abs_pos.mpr (mem_compl_singleton_iff.mp hne)
  have hm : 0 < cutIndex h := Nat.floor_pos.mpr he
  have hc : 0 < (cutIndex h : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨hm,(le_one_div hp hc).mpr (Nat.floor_le (by positivity)),
    (one_div_le hc (by positivity)).mpr ?_⟩
  have ha : 1/|h| < (cutIndex h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : (1:ℝ) ≤ cutIndex h := by exact_mod_cast hm
  rw [show 1/(2*|h|) = (1/|h|)/2 by ring]
  linarith

theorem scaleLog_top : Tendsto scaleLog (𝓝[≠] 0) atTop :=
  Real.tendsto_log_atTop.comp reciprocal_top

theorem h_scaleLog :
    Tendsto (fun h : ℝ => h * scaleLog h) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [scaleLog,one_div,Real.log_inv,Real.log_abs,mul_neg,zero_mul,neg_zero] using
    ((Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).neg

private theorem log_step (x : ℝ) (hx : 0 < x) :
    Real.log (x+1) ≤ Real.log x + 1/x ∧
    Real.log x + 1/(x+1) ≤ Real.log (x+1) := by
  have ha := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div (by positivity) hx.ne',show (x+1)/x - 1 = 1/x by field_simp; ring] at ha
  rw [Real.log_div hx.ne' (by positivity),show x/(x+1) - 1 = -(1/(x+1)) by field_simp; ring] at hb
  constructor <;> linarith

private theorem partial_lower (m : ℕ) :
    Real.log ((m:ℝ)+1) ≤ «partial» m := by
  induction m with
  | zero => simp [«partial»]
  | succ n ih =>
    rw [partial_succ,Nat.cast_succ]
    exact (log_step ((n:ℝ)+1) (by positivity)).1.trans (add_le_add ih le_rfl)

private theorem partial_upper (m : ℕ) :
    «partial» (m+1) ≤ Real.log ((m:ℝ)+1) + 1 := by
  induction m with
  | zero => simp [«partial»]
  | succ n ih =>
    rw [partial_succ (n+1),Nat.cast_succ]
    linarith only [ih,(log_step ((n:ℝ)+1) (by positivity)).2]

theorem partial_cutIndex (h : ℝ) (hh : 0 < cutIndex h) :
    scaleLog h ≤ «partial» (cutIndex h) ∧ «partial» (cutIndex h) ≤ scaleLog h + 1 := by
  have hm : 0 < (cutIndex h : ℝ) := Nat.cast_pos.mpr hh
  have hl : (cutIndex h : ℝ) ≤ 1/|h| := Nat.floor_le (by positivity)
  have hu : 1/|h| < (cutIndex h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : «partial» (cutIndex h) ≤ Real.log (cutIndex h) + 1 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    rw [hn,Nat.cast_succ]
    exact partial_upper n
  exact ⟨(Real.log_le_log (hm.trans_le hl) hu.le).trans (partial_lower _),
    hb.trans (add_le_add (Real.log_le_log hm hl) le_rfl)⟩

theorem partial_scaleLog :
    Tendsto (fun h : ℝ => «partial» (cutIndex h) / scaleLog h) (𝓝[≠] 0) (𝓝 1) := by
  have ht : Tendsto (fun h => 1 + 1 / scaleLog h) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop scaleLog_top)
  have hb : ∀ᶠ h : ℝ in 𝓝[≠] 0, 1 ≤ «partial» (cutIndex h) / scaleLog h ∧
      «partial» (cutIndex h) / scaleLog h ≤ 1 + 1 / scaleLog h := by
    filter_upwards [cutIndex_eventually,scaleLog_top.eventually (eventually_gt_atTop 0)]
      with h hh hp
    obtain ⟨ha,hb⟩ := partial_cutIndex h hh.1
    have hl := div_le_div_of_nonneg_right ha hp.le
    have hu := div_le_div_of_nonneg_right hb hp.le
    rw [div_self hp.ne'] at hl
    rw [add_div,div_self hp.ne'] at hu
    exact ⟨hl,hu⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

#print axioms cutIndex
#print axioms scaleLog
#print axioms cutIndex_eventually
#print axioms scaleLog_top
#print axioms h_scaleLog
#print axioms partial_cutIndex
#print axioms partial_scaleLog

end ADM.Gowdy.VolumeUV
