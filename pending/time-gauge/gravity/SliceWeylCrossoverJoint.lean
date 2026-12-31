import SliceWeylCrossoverShape

/-! # Crossover on the time scale set by the reserve -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Crossover
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open Branch.Coherent (select select_apply select_projection)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

/-- The two nonresonant terms have a uniform bound independent of R. -/
theorem remainder {R : ℕ} (hR : 1 < R) {T : ℝ} (hT : 0 < T) :
    ‖line R T - shape (-(δ R)*T)/4‖ ≤ (5/4)/T := by
  rw [line_exact hR hT.ne',add_sub_cancel_right]
  have h := shape_bound hT.ne'
  rw [abs_of_pos hT] at h
  have hp := positive R
  have hh : 0 < (2+δ R)*T := by positivity
  have hb := shape_bound hh.ne'
  rw [abs_of_pos hh] at hb
  have he : ‖shape ((2+δ R)*T)‖ ≤ 1/T := by
    refine hb.trans ?_
    rw [div_le_div_iff₀ hh hT]
    nlinarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  calc
    _ ≤ (2/T)/2 + (1/T)/4 := by gcongr
    _ = _ := by ring

variable {ι : Type*} {l : Filter ι} {R : ι → ℕ} {T : ι → ℝ} {α : ℝ}

theorem shape_decay {a : ι → ℝ} (ha : Tendsto (fun i => |a i|) l atTop) :
    Tendsto (fun i => shape (a i)) l (𝓝 0) := by
  have h : Tendsto (fun i => 2 / |a i|) l (𝓝 0) := tendsto_const_nhds.div_atTop ha
  refine squeeze_zero_norm' ?_ h
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with i hi
  exact shape_bound (abs_pos.mp hi)

theorem joint (hR : Tendsto R l atTop) (hT : Tendsto T l atTop)
    {z : ℂ} (hz : Tendsto (fun i => shape (-(δ (R i))*T i)) l (𝓝 z)) :
    Tendsto (fun i => line (R i) (T i)) l (𝓝 (z/4)) := by
  have h : Tendsto (fun i => (5/4)/T i) l (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have he : Tendsto (fun i => line (R i) (T i) - shape (-(δ (R i))*T i)/4) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hR.eventually (eventually_gt_atTop 1),hT.eventually (eventually_gt_atTop 0)]
      with i h₁ h₂
    exact remainder h₁ h₂
  simpa only [zero_add,sub_add_cancel] using he.add (hz.div_const 4)

/-- Finite time-to-reserve ratio. The phase sign corresponds to the positive
probing exponential in Line.coefficient. -/
theorem finite_ratio (hR : Tendsto R l atTop) (hT : Tendsto T l atTop)
    (h : Tendsto (fun i => T i / (R i:ℝ)) l (𝓝 α)) :
    Tendsto (fun i => line (R i) (T i)) l (𝓝 (shape (-(α/2)) / 4)) := by
  refine joint hR hT (shape_continuous.continuousAt.tendsto.comp ?_)
  have hd := (h.mul (scaled.comp hR)).neg
  rw [show -(α*(1/2)) = -(α/2) by ring] at hd
  refine hd.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply]
  have hn : (R i:ℝ) ≠ 0 := by positivity
  field_simp

theorem finite_sinc (hR : Tendsto R l atTop) (hT : Tendsto T l atTop)
    (h : Tendsto (fun i => T i / (R i:ℝ)) l (𝓝 α)) :
    Tendsto (fun i => line (R i) (T i)) l
      (𝓝 (phase (-(α/4)) * (Real.sinc (α/4):ℂ) / 4)) := by
  have he := finite_ratio hR hT h
  rw [shape_sinc,show -(α/2)/2 = -(α/4) by ring,Real.sinc_neg] at he
  exact he

theorem short_ratio (hR : Tendsto R l atTop) (hT : Tendsto T l atTop)
    (h : Tendsto (fun i => T i / (R i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => line (R i) (T i)) l (𝓝 (1/4)) := by
  simpa only [zero_div,neg_zero,shape_zero] using finite_ratio hR hT h

theorem long_ratio (hR : Tendsto R l atTop) (hT : Tendsto T l atTop)
    (h : Tendsto (fun i => (R i:ℝ) / T i) l (𝓝 0)) :
    Tendsto (fun i => line (R i) (T i)) l (𝓝 0) := by
  have h' : Tendsto (fun i => (R i:ℝ) / T i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
    filter_upwards [hR.eventually (eventually_gt_atTop 0),hT.eventually (eventually_gt_atTop 0)]
      with i h₁ h₂
    exact div_pos (by positivity) h₂
  have hh : Tendsto (fun i => |-(δ (R i))*T i|) l atTop := by
    refine (h'.inv_tendsto_nhdsGT_zero.atTop_mul_pos (by norm_num : (0:ℝ)<1/2)
      (scaled.comp hR)).congr' ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0),hT.eventually (eventually_gt_atTop 0)]
      with i h₁ h₂
    have hn : (R i:ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply,Pi.inv_apply,abs_mul,abs_neg,abs_of_pos (positive _),abs_of_pos h₂]
    field_simp
  simpa only [zero_div] using joint hR hT (shape_decay hh)

#print axioms remainder
#print axioms finite_ratio
#print axioms finite_sinc
#print axioms short_ratio
#print axioms long_ratio
end ADM.Slice.Tidal.Fock.Crossover
