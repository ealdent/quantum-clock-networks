import SliceWeylCrossoverOrder

/-! # Full unit-frequency contrast is recovered exactly at sublinear durations -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Crossover
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open Branch.Coherent (select select_apply select_projection)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

theorem shape_strict {a : ℝ} (ha : a ≠ 0) : ‖shape a‖ < 1 := by
  have h : a / 2 ≠ 0 := div_ne_zero ha (by norm_num)
  rw [shape_sinc,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    Real.sinc_of_ne_zero h,abs_div,div_lt_one (abs_pos.mpr h)]
  exact Real.abs_sin_lt_abs h

variable {ι : Type*} {l : Filter ι} {R : ι → ℕ} {T : ι → ℝ}

/-- A sequence of shape factors can approach unit modulus only at zero phase slip. -/
private theorem shape_rigid {a : ι → ℝ}
    (h : Tendsto (fun i => ‖shape (a i)‖) l (𝓝 1)) : Tendsto a l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K : Set ℝ := Set.Icc (-4) 4 ∩ {x | ε ≤ |x|}
  have hk : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const continuous_id.abs)
  let f : ℝ → ℝ := fun a => ‖shape a‖
  have hc : IsClosed (f '' K) := (hk.image shape_continuous.norm).isClosed
  have hn : 1 ∉ f '' K := by
    rintro ⟨x,hx,hx'⟩
    exact (shape_strict (abs_pos.mp (hε.trans_le hx.2))).ne hx'
  filter_upwards [h.eventually (hc.isOpen_compl.mem_nhds hn),
    h.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with i hi h₁
  rw [Real.dist_eq,sub_zero]
  by_contra! ha
  have hne := abs_pos.mp (hε.trans_le ha)
  have hh := lt_of_lt_of_le (show 1/2 < ‖shape (a i)‖ from h₁) (shape_bound hne)
  rw [lt_div_iff₀ (abs_pos.mpr hne)] at hh
  have hk' : |a i| ≤ 4 := by linarith
  exact hi ⟨a i,⟨abs_le.mp hk',ha⟩,rfl⟩

/-- This criterion does not assume that the ratio has a limit. It uses only the
amplitude of the measured line, allowing an arbitrary observed phase. -/
theorem full_iff (hR : Tendsto R l atTop) (hT : Tendsto T l atTop) :
    Tendsto (fun i => ‖line (R i) (T i)‖) l (𝓝 (1/4)) ↔
    Tendsto (fun i => T i / (R i:ℝ)) l (𝓝 0) := by
  constructor
  · intro h
    let a : ι → ℝ := fun i => -(δ (R i)) * T i
    have h₁ : Tendsto (fun i => (5/4)/T i) l (𝓝 0) := tendsto_const_nhds.div_atTop hT
    have h₂ : Tendsto (fun i => ‖line (R i) (T i)‖ - ‖shape (a i)/4‖) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h₁
      filter_upwards [hR.eventually (eventually_gt_atTop 1),
        hT.eventually (eventually_gt_atTop 0)] with i hr ht
      rw [Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans (remainder hr ht)
    have h₃ : Tendsto (fun i => ‖shape (a i)‖) l (𝓝 1) := by
      simpa only [sub_sub_cancel,norm_div,Complex.norm_ofNat,sub_zero,
        div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] using (h.sub h₂).mul_const 4
    have h₄ := (shape_rigid h₃).neg.div (scaled.comp hR) (by norm_num : (1:ℝ)/2 ≠ 0)
    rw [neg_zero,zero_div] at h₄
    refine h₄.congr' (Eventually.of_forall fun i => ?_)
    simp only [a,Pi.div_apply,Function.comp_apply,neg_mul,neg_neg]
    rw [mul_comm (R i:ℝ),mul_div_mul_left _ _ (positive _).ne']
  · intro h
    simpa only [norm_div,norm_one,Complex.norm_ofNat] using (short_ratio hR hT h).norm

#print axioms shape_strict
#print axioms full_iff
end ADM.Slice.Tidal.Fock.Crossover
