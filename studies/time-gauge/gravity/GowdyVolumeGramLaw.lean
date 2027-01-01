import GowdyVolumeGramLawActual

/-! # Stability of probabilities on a finite window -/

noncomputable section
namespace ADM.Gowdy.VolumeGramLaw
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape VolumePack
open VolumeGraph VolumeSharp VolumeGram
open Weyl (phase)
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {L M : ℝ → ℝ → ℂ} {l r : ℝ}

theorem density_at (hL : Regular L) (t : ℝ) : Continuous (density L t) := by
  have hp : Continuous (fun c : ℝ => (t,c)) := continuous_const.prodMk continuous_id
  have he := (density_continuous hL).comp hp
  simp only [Function.comp_def] at he
  exact he

theorem window_bound (hL : Regular L) (hM : Regular M) {ε : ℝ}
    (he : ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, ‖L p q - M p q‖ ≤ ε)
    (t : ℝ) (hlr : l ≤ r) :
    |(∫ c in Ioc l r, density L t c) - (∫ c in Ioc l r, density M t c)| ≤
      ε / (2*Real.pi) * (r-l) := by
  have hl := (density_at hL t).integrableOn_Icc (a := l) (b := r) (μ := volume)
  have hm := (density_at hM t).integrableOn_Icc (a := l) (b := r) (μ := volume)
  rw [← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,← integral_sub hl hm,
    ← Real.norm_eq_abs]
  have hb (c : ℝ) (_ : c ∈ Icc l r) : ‖density L t c - density M t c‖ ≤ ε / (2*Real.pi) := by
    rw [Real.norm_eq_abs]
    exact density_bound hL hM he t c
  simpa only [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hlr)] using
    norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hb

variable {ι : Type*} {u : Filter ι} {F : ι → ℝ → ℝ → ℂ}

theorem density_tendsto (hF : ∀ i, Regular (F i)) (hL : Regular L)
    (hu : TendstoUniformlyOn (fun i z => F i z.1 z.2) (fun z => L z.1 z.2) u square)
    (t : ℝ) :
    TendstoUniformly (fun i => density (F i) t) (density L t) u := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hp : 0 < 2*Real.pi := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/2*(2*Real.pi))
    (by positivity)] with i hi c
  rw [Real.dist_eq]
  have hb (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      ‖L p q - F i p q‖ ≤ ε/2*(2*Real.pi) := by
    rw [← dist_eq_norm]
    exact (hi (p,q) ⟨hp,hq⟩).le
  refine (density_bound hL (hF i) hb t c).trans_lt ?_
  rw [mul_div_cancel_right₀ _ hp.ne']
  exact half_lt_self hε

theorem window_tendsto (hF : ∀ i, Regular (F i)) (hL : Regular L)
    (hu : TendstoUniformlyOn (fun i z => F i z.1 z.2) (fun z => L z.1 z.2) u square)
    (t : ℝ) (hlr : l ≤ r) :
    Tendsto (fun i => ∫ c in Ioc l r, density (F i) t c) u
      (𝓝 (∫ c in Ioc l r, density L t c)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < 2*Real.pi := by positivity
  have hd : 0 < r-l+1 := by linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/(r-l+1)*(2*Real.pi))
    (by positivity)] with i hi
  rw [Real.dist_eq,abs_sub_comm]
  have hb (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      ‖L p q - F i p q‖ ≤ ε/(r-l+1)*(2*Real.pi) := by
    rw [← dist_eq_norm]
    exact (hi (p,q) ⟨hp,hq⟩).le
  refine (window_bound hL (hF i) hb t hlr).trans_lt ?_
  rw [mul_div_cancel_right₀ _ hp.ne',div_mul_eq_mul_div,div_lt_iff₀ hd]
  linarith

#print axioms density_at
#print axioms window_bound
#print axioms density_tendsto
#print axioms window_tendsto

end ADM.Gowdy.VolumeGramLaw
