import ConeLocality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The bounded observation agrees with every classical C², L² datum

No growth condition is imposed on the pointwise derivatives. Initial
truncations converge in L² and give identical solutions on each fixed
finite characteristic triangle once the cutoff is sufficiently large.
-/
noncomputable section
namespace ADM.Cone.Volume
open KG KG.Observe KG.Observe.Measurement MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 960000

variable {v κ q V : ℝ} {g : ℝ → ℂ} {Ψ : Field}

theorem trim_tendsto (hv : v ≠ 0) (κ q : ℝ) (hg : ContDiff ℝ 2 g)
    (hi : MemLp g 2 (volume : Measure ℝ)) :
    Tendsto (fun n => prepared hv κ q (trim_c2 n hg) (trim_compact n g))
      atTop (𝓝 (hi.toLp g)) := by
  let w := fun n => prepared hv κ q (trim_c2 n hg) (trim_compact n g)
  have he (n : ℕ) : ‖w n - hi.toLp g‖^2 = ∫ x, ‖trim n g x - g x‖^2 := by
    rw [output_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (w n) (hi.toLp g),hi.coeFn_toLp,
      prepared_ae hv κ q (trim_c2 n hg) (trim_compact n g)] with x hx hy hz
    rw [hx,Pi.sub_apply,hy]
    change ‖prepared hv κ q (trim_c2 n hg) (trim_compact n g) x - _‖^2 = _
    rw [hz]
  have h : Tendsto (fun n => ∫ x, ‖trim n g x - g x‖^2) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖^2)
      (fun n => (((trim_c2 n hg).continuous.sub hg.continuous).norm.pow 2).aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq_norm hi.1).mp hi) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (trim_error n g x) 2
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x^2))]
        with n hn
      simp [trim_exact g hn]
  simp only [integral_zero,← he] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

theorem T_classical (hv : v ≠ 0) (hq : 0 ≤ q) (κ s : ℝ) (hg : ContDiff ℝ 2 g)
    (hi : MemLp g 2 (volume : Measure ℝ)) :
    ⇑(T hv (U_regular κ hq) κ s (hi.toLp g)) =ᵐ[volume]
      fun x => evolve v (U κ q) κ g (s,x) := by
  let w := fun n => prepared hv κ q (trim_c2 n hg) (trim_compact n g)
  let T' := T hv (U_regular κ hq) κ s
  have he (n : ℕ) : ⇑(T' (w n)) =ᵐ[volume] fun x => evolve v (U κ q) κ (trim n g) (s,x) := by
    dsimp only [w,T',prepared]
    rw [T_position]
    exact position_ae s _
  have ht : Tendsto (fun n => T' (w n)) atTop (𝓝 (T' (hi.toLp g))) :=
    (T'.continuous.tendsto _).comp (trim_tendsto hv κ q hg hi)
  obtain ⟨φ,hφ,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr he] with x hx ex
  apply tendsto_nhds_unique hx
  apply tendsto_const_nhds.congr'
  filter_upwards [hφ.tendsto_atTop.eventually (evolve_trim v (U κ q) κ g s x)] with n hn
  exact (ex (φ n) |>.trans hn).symm

theorem observe_classical (hv : v ≠ 0) (hq : 0 ≤ q) (hg : ContDiff ℝ 2 g)
    (hm : MemLp g 2 (volume : Measure ℝ)) (hp : Physical v κ q Ψ)
    (hi : Starts κ g Ψ) (hV : 0 < V) :
    ⇑(observe hv hq κ (Real.log V) (hm.toLp g)) =ᵐ[volume]
      fun x => (adjust κ (Real.log V) : ℂ) * slice Ψ V x := by
  rw [observe,ContinuousLinearMap.smul_apply,slice_data hv hg hp hi hV]
  filter_upwards [Lp.coeFn_smul (gain κ (Real.log V):ℂ)
    (T hv (U_regular κ hq) κ (Real.log V) (hm.toLp g)),
    T_classical hv hq κ (Real.log V) hg hm] with x hs hx
  rw [hs,Pi.smul_apply,smul_eq_mul,hx]
  dsimp only [adjust]
  rw [Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

#print axioms trim_tendsto
#print axioms T_classical
#print axioms observe_classical
end ADM.Cone.Volume
