import GowdyVolumeUVDenseBase

/-! # Totality of squeezed vectors

After removing the first n entries of the geometric vector and
dividing by z^n, continuity at zero gives the nth basis ket.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

theorem geometric_in_span {z : ℂ} (hz : ‖z‖ < 1) :
    geometric z ∈ Submodule.span ℂ (Set.range ray) := by
  have hp : 0 < 1 - ‖z‖^2 := by nlinarith only [hz, norm_nonneg z]
  let r := Real.sqrt (1 - ‖z‖^2)
  let u := (r:ℂ)⁻¹
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hu : u ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  have hd : ‖u‖^2 - ‖z*u‖^2 = 1 := by
    rw [norm_mul, mul_pow, ← one_sub_mul]
    unfold u
    rw [norm_inv, Complex.norm_of_nonneg hr.le, inv_pow, show r^2 = 1 - ‖z‖^2 from
      Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  let y : Labels := ⟨(u,z*u),hd⟩
  have he : u • ray y = geometric z := by
    change u • u⁻¹ • geometric (z*u/u) = _
    rw [mul_div_cancel_right₀ _ hu, smul_inv_smul₀ hu]
  rw [← he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)

private def series (n : ℕ) (z : ℂ) : Oscillator := ∑' j : ℕ, z^j • ket (j+n)

private theorem series_sum (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ => z^j • ket (j+n)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz) ?_
  intro j
  rw [norm_smul, norm_pow, ket_norm, mul_one]

private theorem series_step (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    series n z = ket n + z • series (n+1) z := by
  unfold series
  rw [(series_sum n hz).tsum_eq_zero_add, pow_zero, one_smul, zero_add,
    ← (series_sum (n+1) hz).tsum_const_smul]
  congr 1
  refine tsum_congr fun j => ?_
  rw [pow_succ', mul_smul, Nat.add_assoc, Nat.add_comm 1 n]

private theorem series_zero (n : ℕ) : series n 0 = ket n := by
  rw [series_step n (show ‖(0:ℂ)‖ < 1 by simp), zero_smul, add_zero]

private theorem series_limit (n : ℕ) :
    Tendsto (series n) (𝓝[≠] (0:ℂ)) (𝓝 (ket n)) := by
  have h : ContinuousOn (series n) (Metric.closedBall 0 (1/2)) := by
    refine continuousOn_tsum (f := fun (j : ℕ) (z : ℂ) => z^j • ket (j+n))
      (fun j => ((continuous_id.pow j).smul continuous_const).continuousOn)
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
    intro j z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_smul, norm_pow, ket_norm, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hz j
  rw [← series_zero n]
  exact tendsto_nhdsWithin_of_tendsto_nhds
    (h.continuousAt (Metric.closedBall_mem_nhds _ (by norm_num))).tendsto

private theorem ket_mem {S : Submodule ℂ Oscillator} (hS : IsClosed (S : Set Oscillator))
    (h : ∀ z : ℂ, ‖z‖ < 1 → geometric z ∈ S) (n : ℕ) : ket n ∈ S := by
  have limit (i : ℕ) (hi : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → series i z ∈ S) :
      ket i ∈ S := by
    apply hS.mem_of_tendsto (series_limit i)
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with z hn hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hi z (mem_compl_singleton_iff.mp hn) hz
  apply limit
  induction n with
  | zero => exact fun z _ hz => h z hz
  | succ n ih =>
    intro z hn hz
    have hs := series_step n hz
    have hm := S.sub_mem (ih z hn hz) (limit n ih)
    rw [hs, add_sub_cancel_left] at hm
    simpa only [inv_smul_smul₀ hn] using S.smul_mem z⁻¹ hm

theorem ray_dense : Dense (↑(Submodule.span ℂ (Set.range ray)) : Set Oscillator) := by
  let K := Submodule.span ℂ (Set.range ray)
  let S := K.topologicalClosure
  have hs : IsClosed (S : Set Oscillator) := K.isClosed_topologicalClosure
  have hk : ∀ n, ket n ∈ S := ket_mem hs (fun _ hz =>
    K.le_topologicalClosure (geometric_in_span hz))
  intro x
  change x ∈ S
  apply hs.mem_of_tendsto (lp.hasSum_single (by norm_num) x)
  filter_upwards with F
  refine S.sum_mem (fun i _ => ?_)
  have hx := S.smul_mem (x i) (hk i)
  rw [ket, ← lp.single_smul, smul_eq_mul, mul_one] at hx
  exact hx

#print axioms geometric_in_span
#print axioms ray_dense

end ADM.Gowdy.VolumeUV
