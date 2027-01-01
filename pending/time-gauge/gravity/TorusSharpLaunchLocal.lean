import TorusSharpLaunchMoment

/-! # Localization determines the (possibly rounded) shear center -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc Space neutral ket law matrix coeff momentum analyze)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open AntiWick.Infinite (diagonal_integrable resolution_sq component)
open AntiWick.Infinite.Packet (Labels Localized scaled scaled_measurable scaled_bound husimi)
variable {i : Fin 5} {z : ℂ} {x : ↥neutral} {h : ℝ}

private def mismatch (i : Fin 5) (c : ℂ) (a : Labels) : ℝ := min (‖a (mode i) - c‖^2) 1

private theorem mismatch_bound (i : Fin 5) (c : ℂ) (a : Labels) :
    |mismatch i c a| ≤ 1 := by
  unfold mismatch
  rw [abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
  exact min_le_right _ _

private theorem mismatch_cont (i : Fin 5) (c : ℂ) : Continuous (mismatch i c) := by
  unfold mismatch
  fun_prop

private theorem mismatch_invariant (i : Fin 5) (c : ℂ) (k : Fin 3) :
    AntiWick.Invariant (AntiWick.Infinite.component k) (mismatch i c) := by
  intro t a
  simp [mismatch,AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component,mode]

private theorem mismatch_triangle (hh : 0 < h) (c z : ℂ) (i : Fin 5) (a : Labels) :
    min (‖Real.sqrt h • z - c‖^2) 1 ≤
      2 * mismatch i c (Real.sqrt h • a) + 2*h * ‖a (mode i) - z‖^2 := by
  unfold mismatch
  rw [Pi.smul_apply]
  by_cases hv : ‖Real.sqrt h • a (mode i) - c‖^2 ≤ 1
  · rw [min_eq_left hv]
    refine le_trans (min_le_left _ _) ?_
    have ht := dist_triangle (Real.sqrt h • z) (Real.sqrt h • a (mode i)) c
    simp only [dist_eq_norm] at ht
    rw [norm_sub_rev (Real.sqrt h • z) (Real.sqrt h • a (mode i)),← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] at ht
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ht 2) ?_
    have he : (Real.sqrt h * ‖a (mode i) - z‖)^2 = h * ‖a (mode i) - z‖^2 := by
      rw [mul_pow,Real.sq_sqrt hh.le]
    nlinarith [sq_nonneg (Real.sqrt h * ‖a (mode i) - z‖ -
      ‖Real.sqrt h • a (mode i) - c‖)]
  rw [min_eq_right (not_le.mp hv).le]
  refine le_trans (min_le_right _ _) ?_
  linarith [mul_nonneg hh.le (sq_nonneg ‖a (mode i) - z‖)]

private theorem mismatch_approx (he : EigenSlot i z x) (hx : ‖x‖ = 1) (hh : 0 < h)
    (c : ℂ) : min (‖Real.sqrt h • z - c‖^2) 1 ≤ 2 * husimi x h (mismatch i c) + 2*h := by
  let M := min (‖Real.sqrt h • z - c‖^2) 1
  have hm := diagonal_integrable (AntiWick.Infinite.Packet.scaled (mismatch i c) h)
    (scaled_measurable (mismatch_cont i c).measurable h) (scaled_bound (mismatch_bound i c) h) x.val
  have hk := diagonal_integrable (fun _ => M) measurable_const (C:=|M|) (fun _ => le_rfl) x.val
  obtain ⟨hv,hv'⟩ := he.husimi_variance hx
  have ht := integral_mono hk ((hm.const_mul 2).add ((hv.const_mul (2*h)))) (fun a => by
    dsimp only [Pi.add_apply,AntiWick.Infinite.Packet.scaled]
    rw [← mul_assoc (2:ℝ),← mul_assoc (2*h),← add_mul]
    exact mul_le_mul_of_nonneg_right (mismatch_triangle hh c z i a) (sq_nonneg _))
  simp only [Pi.add_apply] at ht
  rw [integral_add (hm.const_mul 2) (hv.const_mul (2*h)),integral_const_mul,resolution_sq,
      Submodule.norm_coe,hx,one_pow,mul_one,integral_const_mul,integral_const_mul,hv',mul_one] at ht
  exact ht

/-- Product-topology localization alone does not control an unbounded test.
The exact unit Husimi variance of the eigenstate makes the bounded mismatch
test sufficient to identify the rescaled sharp label. -/
theorem eigen_label_tendsto {α : Labels} {ψ : ℝ → ↥neutral} {ζ : ℝ → ℂ}
    (hp : Localized α ψ) (he : ∀ h > 0, EigenSlot i (ζ h) (ψ h)) :
    Tendsto (fun h => Real.sqrt h • ζ h) (𝓝[>] 0) (𝓝 (α (mode i))) := by
  let c := α (mode i)
  have ht := hp.husimi_limit (mismatch i c) (mismatch_cont i c).measurable (mismatch_bound i c)
    (mismatch_invariant i c) (mismatch_cont i c).continuousAt
  rw [show mismatch i c α = 0 by simp [mismatch,c]] at ht
  have hq : Tendsto (fun h => 2 * husimi (ψ h) h (mismatch i c) + 2*h)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (ht.const_mul 2).add (hid.const_mul 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,hq.eventually (gt_mem_nhds
    (lt_min (sq_pos_of_pos hε) zero_lt_one))] with h hh h'
  have hm := (mismatch_approx (he h hh) (hp.unit h hh) hh c).trans_lt h'
  have hn := min_lt_iff.mp hm
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le
    ((hn.resolve_right (not_lt.mpr (min_le_right _ _))).trans_le (min_le_left _ _))

#print axioms eigen_label_tendsto
end ADM.Quantum.Sharp.Free
