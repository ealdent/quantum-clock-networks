import ModularTime.BandMotion
noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest

namespace Band

variable {ν : Measure ℝ}

theorem freq_bound (h : InBand ν) : Bounded ν (fun x : ℝ => (x:ℂ)) := by
  refine ⟨Complex.continuous_ofReal,?_⟩
  filter_upwards [h] with x b
  rw [Complex.norm_real,Real.norm_of_nonneg b.1]
  exact b.2

def energy (h : InBand ν) : Space ν →L[ℂ] Space ν := (freq_bound h).operator

theorem energy_apply (h : InBand ν) (v : Space ν) :
    ∀ᵐ x ∂ν, energy h v x = (x:ℂ) * v x := (freq_bound h).apply v

theorem energy_sym (h : InBand ν) (v w : Space ν) :
    ⟪energy h v,w⟫_ℂ = ⟪v,energy h w⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [energy_apply h v,energy_apply h w] with x a b
  rw [a,b,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem energy_pos (h : InBand ν) (v : Space ν) :
    0 ≤ (⟪v,energy h v⟫_ℂ).re := by
  rw [L2.inner_def,← RCLike.re_to_complex,← integral_re (L2.integrable_inner _ _)]
  apply integral_nonneg_of_ae
  filter_upwards [energy_apply h v,h] with x a b
  change 0 ≤ RCLike.re ⟪v x,energy h v x⟫_ℂ
  rw [a,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,RCLike.re_to_complex,Complex.ofReal_re]
  exact mul_nonneg b.1 (sq_nonneg _)

theorem energy_le (h : InBand ν) (v : Space ν) : ‖energy h v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using (freq_bound h).norm v

theorem remainder {t s x : ℝ} (h : x ∈ Icc (0:ℝ) 1) (d : |t-s| ≤ 1) (v : ℂ) :
    ‖phase t x*v - phase s x*v - ↑(t-s)*(Complex.I*(x*(phase s x*v)))‖ ≤ |t-s|^2 * ‖v‖ := by
  let z : ℂ := ↑((t-s)*x) * Complex.I
  have b : ‖z‖ ≤ |t-s| := by
    unfold z
    rw [mul_comm,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h.2
  have e : phase t x = Complex.exp z * phase s x := by
    change phase t x = phase (t-s) x * _
    rw [← ph_add,sub_add_cancel]
  rw [e,show Complex.exp z * phase s x*v-phase s x*v-↑(t-s)*(Complex.I*(x*(phase s x*v))) =
    (Complex.exp z-1-z)*(phase s x*v) by
      have zz : z = ↑(t-s)*(x:ℂ)*Complex.I := by rw [← Complex.ofReal_mul]
      rw [show (Complex.exp z-1-z)*(phase s x*v) =
        (Complex.exp z-1)*(phase s x*v)-z*(phase s x*v) by ring,zz]
      ring,
    norm_mul,norm_mul,unit,one_mul]
  exact mul_le_mul_of_nonneg_right ((Complex.norm_exp_sub_one_sub_id_le (b.trans d)).trans
    (pow_le_pow_left₀ (norm_nonneg _) b _)) (norm_nonneg _)

theorem equation (h : InBand ν) (s : ℝ) (v : Space ν) :
    HasDerivAt (fun t => flow ν t v) (Complex.I • energy h (flow ν s v)) s := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_abs_sub_lt s (show (0:ℝ) < 1 by norm_num),
    eventually_abs_sub_lt s (show 0 < c/(‖v‖+1) by positivity)] with t d u
  obtain b := (lt_div_iff₀ (show 0 < ‖v‖+1 by positivity)).mp u
  rw [Real.norm_eq_abs]
  refine le_trans (b := |t-s|^2 * ‖v‖) (Lp.norm_le_mul_norm_of_ae_le_mul ?_) ?_
  · let w := energy h (flow ν s v)
    filter_upwards [flow_apply t v,flow_apply s v,energy_apply h (flow ν s v),
      Lp.coeFn_smul Complex.I w,Lp.coeFn_smul (t-s) (Complex.I • w),
      Lp.coeFn_sub (flow ν t v) (flow ν s v),
      Lp.coeFn_sub (flow ν t v - flow ν s v) ((t-s) • (Complex.I • w)),h]
        with x p q r e f g j k
    change w x = _ at r
    change ‖(flow ν t v - flow ν s v - (t-s) • (Complex.I • w) : Space ν) x‖ ≤ _
    simp only [j,Pi.sub_apply,g,p,q,f,Pi.smul_apply,e,r,Complex.real_smul,smul_eq_mul]
    exact remainder k d.le _
  nlinarith [mul_le_mul_of_nonneg_right b.le (abs_nonneg (t-s)),sq_nonneg |t-s|]

end Band
end ModularTime.Alarm

