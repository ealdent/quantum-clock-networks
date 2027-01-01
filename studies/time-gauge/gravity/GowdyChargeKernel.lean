import GowdyChargeKernelInner

/-! # Totality of the charged columns

Inside the disk of radius one half each weighted power series and each of
its tails converges uniformly. Removing one term and dividing by the
parameter recovers all the basis kets in the closed linear span.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

private theorem coeff_ge (d j : ℕ) : 1 ≤ ‖coeff d j‖ := by
  rw [coeff, Mode.root, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.one_le_sqrt]
  exact_mod_cast Nat.choose_pos (show d ≤ j + d by omega)

private def series (d n : ℕ) (z : ℂ) : Oscillator :=
  ∑' j : ℕ, z^j • coeff d (j+n) • ket (j+n)

private theorem majorant (d n : ℕ) :
    Summable (fun j : ℕ => ((j+n+d).choose d : ℝ) * (1/2)^j) := by
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one d
    (show ‖(1/2 : ℝ)‖ < 1 by norm_num)).summable
  refine (((summable_nat_add_iff n).mpr hs).div_const ((1/2 : ℝ)^n)).congr ?_
  intro j
  rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

private theorem term_bound (d n j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖z^j • coeff d (j+n) • ket (j+n)‖ ≤ ((j+n+d).choose d : ℝ) * (1/2)^j := by
  rw [norm_smul, norm_smul, ket_norm, mul_one, norm_pow, mul_comm, ← coeff_norm_sq d (j+n)]
  exact mul_le_mul (by nlinarith [coeff_ge d (j+n)])
    (pow_le_pow_left₀ (norm_nonneg _) hz j) (by positivity) (sq_nonneg _)

private theorem series_sum (d n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    Summable (fun j : ℕ => z^j • coeff d (j+n) • ket (j+n)) :=
  Summable.of_norm_bounded (majorant d n) (fun j => term_bound d n j hz)

private theorem series_step (d n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    series d n z = coeff d n • ket n + z • series d (n+1) z := by
  unfold series
  rw [(series_sum d n hz).tsum_eq_zero_add, pow_zero, one_smul, zero_add,
    ← (series_sum d (n+1) hz).tsum_const_smul]
  congr 1
  refine tsum_congr fun j => ?_
  rw [pow_succ', mul_smul, Nat.add_assoc, Nat.add_comm 1 n]

private theorem series_limit (d n : ℕ) :
    Tendsto (series d n) (𝓝[≠] (0:ℂ)) (𝓝 (coeff d n • ket n)) := by
  have h : ContinuousOn (series d n) (Metric.closedBall 0 (1/2)) := by
    refine continuousOn_tsum
      (f := fun (j : ℕ) (z : ℂ) => z^j • coeff d (j+n) • ket (j+n))
      (fun j => ((continuous_id.pow j).smul continuous_const).continuousOn)
      (majorant d n) ?_
    intro j z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact term_bound d n j hz
  have h0 : series d n 0 = coeff d n • ket n := by
    rw [series_step d n (show ‖(0:ℂ)‖ ≤ 1/2 by norm_num), zero_smul, add_zero]
  rw [← h0]
  exact tendsto_nhdsWithin_of_tendsto_nhds
    (h.continuousAt (Metric.closedBall_mem_nhds _ (by norm_num))).tendsto

private theorem series_in_span (d : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    series d 0 z ∈ Submodule.span ℂ (Set.range (state d)) := by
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
  have he : u^(d+1) • state d y = series d 0 z := by
    ext j
    rw [lp.coeFn_smul, Pi.smul_apply, state_apply, amp]
    change u^(d+1) * (coeff d j * (u⁻¹)^(d+1) * (z*u/u)^j) = _
    rw [mul_div_cancel_right₀ _ hu, inv_pow u, ← coordinate_apply j (series d 0 z),
      series, (coordinate j).map_tsum (series_sum d 0 hz), tsum_eq_single j]
    · rw [map_smul, map_smul, coordinate_apply, Nat.add_zero j, ket_apply, if_pos rfl,
        smul_eq_mul, smul_eq_mul, mul_one]
      field_simp
    · intro k hk
      rw [map_smul, map_smul, coordinate_apply, Nat.add_zero k, ket_apply, if_neg (Ne.symm hk),
        smul_zero, smul_zero]
  rw [← he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)

theorem state_dense (d : ℕ) :
    Dense (↑(Submodule.span ℂ (Set.range (state d))) : Set Oscillator) := by
  let K := Submodule.span ℂ (Set.range (state d))
  let S := K.topologicalClosure
  have hs : IsClosed (S : Set Oscillator) := K.isClosed_topologicalClosure
  have limit (i : ℕ) (hi : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1/2 → series d i z ∈ S) :
      coeff d i • ket i ∈ S := by
    apply hs.mem_of_tendsto (series_limit d i)
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/2))]
      with z hn hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hi z (mem_compl_singleton_iff.mp hn) hz
  have hk (n : ℕ) : ket n ∈ S := by
    have hc : coeff d n ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (coeff_ge d n))
    suffices h : coeff d n • ket n ∈ S by
      simpa only [inv_smul_smul₀ hc] using S.smul_mem (coeff d n)⁻¹ h
    apply limit
    clear hc
    induction n with
    | zero => exact fun _ _ hz => K.le_topologicalClosure (series_in_span d hz)
    | succ n ih =>
      intro z hn hz
      have hm := S.sub_mem (ih z hn hz) (limit n ih)
      rw [series_step d n hz, add_sub_cancel_left] at hm
      simpa only [inv_smul_smul₀ hn] using S.smul_mem z⁻¹ hm
  intro x
  change x ∈ S
  apply hs.mem_of_tendsto (lp.hasSum_single (by norm_num) x)
  filter_upwards with F
  refine S.sum_mem fun i _ => ?_
  have hx := S.smul_mem (x i) (hk i)
  rw [ket, ← lp.single_smul, smul_eq_mul, mul_one] at hx
  exact hx

#print axioms state_dense

end ADM.Gowdy.VolumeUV.Charged
