import TorusGravitonSurveyClusterBase

/-! # Quantitative localization of twelve physical probes at six moving radii -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open LatticeCharge (Site)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Cluster

variable {n r : ℕ} {j : Probe}

theorem freq_sq (hn : 0 < n) (j : Probe) (r : ℕ) :
    siteFreq (point n j r)^2 =
      ((multiple j.1:ℝ)*(n:ℝ)^4)^2 + (⌊transverse n j.1⌋₊:ℝ)^2 +
        (6*(r:ℝ) + j.1.val + 1)^2 := by
  change (Real.sqrt (∑ k : Fin 3, ((point n j r).1.val k : ℝ)^2))^2 = _
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),Fin.sum_univ_three]
  have hm : 0 < multiple j.1 := (multiple_bounds _).1
  have hx : max 1 (multiple j.1 * n^4) = multiple j.1 * n^4 :=
    max_eq_right (Nat.succ_le_of_lt (by positivity))
  simp [point,hx]
  ring

theorem lower (hn : 0 < n) (j : Probe) (r : ℕ) :
    (n:ℝ)^4 ≤ siteFreq (point n j r) := by
  have hm : 1 ≤ (multiple j.1:ℝ) := by exact_mod_cast (multiple_bounds j.1).1
  have hx := le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4) hm
  have e := (pow_le_pow_left₀ (by positivity) hx 2).trans
    ((le_add_of_nonneg_right (sq_nonneg (⌊transverse n j.1⌋₊:ℝ))).trans
      (le_add_of_nonneg_right (sq_nonneg (6*(r:ℝ) + j.1.val + 1))))
  rw [← freq_sq hn] at e
  exact le_of_sq_le_sq e (siteFreq_pos _).le

theorem transverse_sq (n : ℕ) (j : Tag) :
    transverse n j ^ 2 = 2 * (multiple j : ℝ) * offset j * (n:ℝ)^4 := by
  have ho := (offset_bounds j).1
  exact Real.sq_sqrt (by positivity)

theorem round_error (n : ℕ) (j : Tag) :
    |(⌊transverse n j⌋₊:ℝ)^2 - transverse n j ^ 2| ≤ 8*(n:ℝ)^2 := by
  let x := transverse n j
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hu : x ≤ 4*(n:ℝ)^2 := by
    have hm : (multiple j:ℝ) ≤ 2 := by exact_mod_cast (multiple_bounds j).2
    have hb := mul_le_mul hm (offset_bounds j).2 (offset_bounds j).1 (by norm_num)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [show x = transverse n j from rfl,transverse_sq]
    nlinarith only [mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ (n:ℝ)^4 by positivity),
      show (0:ℝ) ≤ (n:ℝ)^4 by positivity]
  have hf := Nat.floor_le hx
  have e := mul_le_mul (show x - ⌊x⌋₊ ≤ 1 by linarith only [Nat.lt_floor_add_one x])
    (show x + ⌊x⌋₊ ≤ 8*(n:ℝ)^2 by linarith only [hf,hu]) (by positivity) (by norm_num)
  change |(⌊x⌋₊:ℝ)^2 - x^2| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (by positivity) hf 2))]
  linarith only [e]

theorem sq_error (hr : r < n) (j : Probe) :
    |siteFreq (point n j r)^2 - center n j.1 ^ 2| ≤ 53*(n:ℝ)^2 := by
  have hn : 0 < n := Nat.zero_lt_of_lt hr
  have hv : (6*(r:ℝ) + j.1.val + 1) ≤ 6*n := by
    exact_mod_cast (show 6*r+j.1.val+1 ≤ 6*n by omega)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := one_le_pow₀ h₁ (n:=2)
  have ho := pow_le_pow_left₀ (offset_bounds j.1).1 (offset_bounds j.1).2 2
  have h₃ := (abs_le.mp (round_error n j.1))
  rw [transverse_sq] at h₃
  rw [freq_sq hn,center,carrier]
  exact abs_le.mpr ⟨by linarith only [h₃.1,ho,h₂,sq_nonneg (6*(r:ℝ) + j.1.val + 1)],
    by linarith only [h₃.2,pow_le_pow_left₀ (by positivity) hv 2,h₂,sq_nonneg (offset j.1)]⟩

end Cluster

theorem group_lower {n : ℕ} {j : Probe} {i : Site} (hi : i ∈ group n j) :
    (n:ℝ)^4 ≤ siteFreq i := by
  obtain ⟨r,hr,rfl⟩ := group_mem hi
  exact Cluster.lower (Nat.zero_lt_of_lt hr) _ _

/-- The frequency uncertainty is at most 27/n², including the first group. -/
theorem group_error {n : ℕ} {j : Probe} {i : Site} (hi : i ∈ group n j) :
    |siteFreq i - center n j.1| ≤ 27 / (n:ℝ)^2 := by
  have h := group_lower hi
  obtain ⟨r,hr,rfl⟩ := group_mem hi
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hr)
  have hc : (n:ℝ)^4 ≤ center n j.1 := by
    have hm : 1 ≤ (multiple j.1:ℝ) := by exact_mod_cast (Cluster.multiple_bounds _).1
    exact (le_mul_of_one_le_left (by positivity) hm).trans
      (le_add_of_nonneg_right (Cluster.offset_bounds _).1)
  have hd : 2*(n:ℝ)^4 ≤ siteFreq (Cluster.point n j r) + center n j.1 := by
    linarith only [h,hc]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2*(n:ℝ)^4)
  refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg ((by positivity : (0:ℝ) ≤ 2*(n:ℝ)^4).trans hd),← abs_mul,
    mul_comm (_ - _) (_ + _),← sq_sub_sq]
  refine (Cluster.sq_error hr j).trans ?_
  rw [show 27/(n:ℝ)^2 * (2*(n:ℝ)^4) = 54*(n:ℝ)^2 by field_simp; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem group_close {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j, ∀ i ∈ group n j, |siteFreq i - center n j.1| < ε := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => 27/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  filter_upwards [hz.eventually (gt_mem_nhds he)] with n hn j i hi
  exact (group_error hi).trans_lt hn

theorem group_freq :
    ∀ᶠ n : ℕ in atTop, ∀ j, ∀ i ∈ group n j, (n:ℝ)^4 ≤ siteFreq i ∧
      siteFreq i ≤ 4 * (n:ℝ)^5 := by
  filter_upwards [eventually_ge_atTop 2,group_close (show (0:ℝ) < 1 by norm_num)]
    with n hn h j i hi
  refine ⟨group_lower hi,?_⟩
  have hm : (multiple j.1:ℝ) ≤ 2 := by exact_mod_cast (Cluster.multiple_bounds _).2
  have hx : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : (1:ℝ) ≤ n := by linarith only [hx]
  have hb := (abs_lt.mp (h j i hi)).2
  rw [center,carrier] at hb
  linarith only [hb,Cluster.offset_bounds j.1 |>.2,
    mul_le_mul_of_nonneg_right hm (show (0:ℝ) ≤ (n:ℝ)^4 by positivity),
    pow_le_pow_right₀ hq (show 4 ≤ 5 by decide),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 5]

#print axioms group_lower
#print axioms group_error
#print axioms group_close
#print axioms group_freq

end ADM.Quantum.Osgood.Pair.Survey
