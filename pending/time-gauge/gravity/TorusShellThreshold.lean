import TorusShellCutoff

/-! # Sharp criterion for the full logarithmic mode sections -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def ratio (h n : ℝ) := Real.exp (-2*n) / h / Real.log (2+n)

private theorem term_ge {h n M : ℝ} (hh : 0 < h) (hn : 0 ≤ n) (hM : 0 < M)
    (hr : ratio h n ≤ M) {i : Site} (hi : n-2 < cost i) :
    (2+n)⁻¹ ≤ leakage b h (Real.exp 4 * M)⁻¹ i := by
  have hl : 0 < Real.log (2+n) := Real.log_pos (by linarith)
  have ht := (div_le_iff₀ hl).mp hr
  have he : LatticeAtlas.envelope (idx i 0)^2 ≤ Real.exp 4 * Real.exp (-2*n) := by
    rw [envelope_eq,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  have hs : LatticeAtlas.envelope (idx i 0)^2 / h ≤
      Real.exp 4 * M * Real.log (2+n) := by
    refine (div_le_div_of_nonneg_right he hh.le).trans ?_
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
  have h1 : 0 < 2 + n := by linarith
  have heq : (2+n)⁻¹ = Real.exp (-Real.log (2+n)) := by rw [Real.exp_neg,Real.exp_log h1]
  rw [heq,leakage,Real.exp_le_exp,neg_le_neg_iff,div_mul_eq_div_div,mul_div_assoc]
  refine (div_le_self (by positivity) (one_le_pow₀ (gain_one b i))).trans ?_
  exact (inv_mul_le_iff₀ (by positivity)).mpr hs

theorem total_ge {h n M : ℝ} (hh : 0 < h) (hn : 512 ≤ n) (hM : 0 < M)
    (hr : ratio h n ≤ M) :
    1 ≤ total b h (Real.exp 4 * M)⁻¹ (cutoff n) := by
  obtain ⟨T,hT,hs⟩ := outer n
  have ht : T ⊆ cutoff n := fun i hi => mem_cutoff.mpr (hs i hi).2
  have hp : 0 < 2+n := by linarith
  calc
    1 = (2+n) * (2+n)⁻¹ := (mul_inv_cancel₀ hp.ne').symm
    _ ≤ (T.card:ℝ) * (2+n)⁻¹ :=
      mul_le_mul_of_nonneg_right (hT ▸ count_outer hn) (by positivity)
    _ = ∑ _i ∈ T, (2+n)⁻¹ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ total b h (Real.exp 4 * M)⁻¹ T := Finset.sum_le_sum
      (fun i hi => term_ge b hh (by linarith) hM hr (hs i hi).1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => (Real.exp_pos _).le)

theorem critical_ratio {n : ℝ → ℝ} {B : ℝ → ScaleTT.Frame}
    (hn : Tendsto n (𝓝[>] 0) atTop) (hJ : Criterion B (fun h => cutoff (n h))) :
    Tendsto (fun h => ratio h (n h)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun A => ?_
  let M := max 1 A
  have hm : 0 < M := lt_max_of_lt_left zero_lt_one
  have he := hJ (Real.exp 4 * M)⁻¹ (by positivity)
  filter_upwards [self_mem_nhdsWithin,hn.eventually (eventually_ge_atTop 512),
    he.eventually (gt_mem_nhds zero_lt_one)] with h hh ht hc
  exact (le_max_right (1:ℝ) A).trans (le_of_not_ge (fun hr =>
    not_le.mpr hc (total_ge (B h) hh ht hm hr)))

#print axioms critical_ratio


private theorem term_le {h n K η : ℝ} (hh : 0 < h) (hn : 0 ≤ n) (hη : 0 < η)
    (hr : 4*K^2/η ≤ ratio h n) {i : Site} (hK : gain b i ≤ K) (hi : cost i ≤ n) :
    leakage b h η i ≤ ((2+n)^4)⁻¹ := by
  have hl : 0 < Real.log (2+n) := Real.log_pos (by linarith)
  have ht := (le_div_iff₀ hl).mp hr
  rw [div_mul_eq_mul_div,div_le_iff₀' hη] at ht
  have he : Real.exp (-2*n) ≤ LatticeAtlas.envelope (idx i 0)^2 := by
    rw [envelope_eq,sq,← Real.exp_add,Real.exp_le_exp]
    linarith
  have h1 : 0 < 2+n := by linarith
  have heq : ((2+n)^4)⁻¹ = Real.exp (-((4:ℝ) * Real.log (2+n))) := by
    rw [Real.exp_neg,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log h1]
  have hg := gain_pos b i
  rw [heq,leakage,Real.exp_le_exp,neg_le_neg_iff,div_mul_eq_div_div,mul_div_assoc,
    le_div_iff₀ (sq_pos_of_pos hg)]
  calc
    _ ≤ 4 * Real.log (2+n) * K^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hg.le hK 2) (by positivity)
    _ = 4*K^2 * Real.log (2+n) := by ring
    _ ≤ η * (Real.exp (-2*n) / h) := ht
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hh.le) hη.le

theorem total_le {h n K η : ℝ} (hh : 0 < h) (hn : 0 ≤ n) (hη : 0 < η)
    (hr : 4*K^2/η ≤ ratio h n) (hK : ∀ i ∈ cutoff n, gain b i ≤ K) :
    total b h η (cutoff n) ≤ 16 / (2+n) := by
  have h1 : 0 < 2+n := by linarith
  calc
    _ ≤ ∑ _i ∈ cutoff n, ((2+n)^4)⁻¹ := Finset.sum_le_sum
      (fun i hi => term_le b hh hn hη hr (hK i hi) (mem_cutoff.mp hi))
    _ = ((cutoff n).card:ℝ) * ((2+n)^4)⁻¹ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 16 * (2+n)^3 * ((2+n)^4)⁻¹ := mul_le_mul_of_nonneg_right (count_le hn) (by positivity)
    _ = _ := by field_simp

theorem ratio_suffices {n : ℝ → ℝ} {B : ℝ → ScaleTT.Frame} {K : ℝ}
    (hn : Tendsto n (𝓝[>] 0) atTop)
    (hK : ∀ᶠ h in 𝓝[>] 0, ∀ i ∈ cutoff (n h), gain (B h) i ≤ K)
    (hr : Tendsto (fun h => ratio h (n h)) (𝓝[>] 0) atTop) :
    Criterion B (fun h => cutoff (n h)) := by
  intro η hη
  have h0 : Tendsto (fun h => 2 + n h) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hn.eventually (eventually_ge_atTop M)] with h hh using by linarith
  have h1 := h0.inv_tendsto_atTop.const_mul (16:ℝ)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall (fun _ => total_nonneg _ _ _ _)) ?_ h1
  filter_upwards [self_mem_nhdsWithin,hn.eventually (eventually_ge_atTop 0),
    hK,hr.eventually (eventually_ge_atTop (4*K^2/η))] with h hh hnn hb ht
  change _ ≤ 16 * (2+n h)⁻¹
  rw [← div_eq_mul_inv]
  exact total_le (B h) hh hnn hη ht hb

#print axioms ratio_suffices

end ADM.Quantum.AntiWick.Infinite.Shell
