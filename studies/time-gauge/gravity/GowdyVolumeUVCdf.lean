import GowdyVolumeFlow

/-! # Volume threshold masses for arbitrary incoming states

The distribution has total mass equal to the squared Hilbert norm. A
positive boost sends all the mass past each fixed threshold. This
remains valid for inputs converging in norm, with no support or moment
condition. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVCdf
open Filter Set MeasureTheory History
open scoped Topology
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
open ArealFourier (fourier)
open ArealWindow VolumeFlow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def cdf (x : Kin E) (c : ℝ) : ℝ := ‖left c (fourier x)‖^2

theorem cdf_mono (x : Kin E) : Monotone (cdf x) := by
  intro a b hab
  exact pow_le_pow_left₀ (norm_nonneg _) (event_mono measurableSet_Iic measurableSet_Iic
    (Iic_subset_Iic.mpr hab) (fourier x)) 2

theorem cdf_bot (x : Kin E) : Tendsto (cdf x) atBot (𝓝 0) := by
  have h : Tendsto (fun c : ℝ => ‖left c (fourier x)‖) atBot (𝓝 0) := by
    refine event_vanish (ι := ℝᵒᵈ) (A := fun c => Iic (OrderDual.ofDual c))
      (fun _ => measurableSet_Iic) (fun _ _ h => Iic_subset_Iic.mpr h) ?_ (fourier x)
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h : p ≤ p-1 := mem_iInter.mp hp (OrderDual.toDual (p-1))
    linarith
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using h.pow 2

theorem cdf_top (x : Kin E) : Tendsto (cdf x) atTop (𝓝 (‖x‖^2)) := by
  have h : Tendsto (fun c : ℝ => ‖right c (fourier x)‖) atTop (𝓝 0) := by
    refine event_vanish (A := fun c : ℝ => Ioi c) (fun _ => measurableSet_Ioi)
      (fun _ _ h => Ioi_subset_Ioi h) ?_ (fourier x)
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact lt_irrefl p (mem_iInter.mp hp p)
  have he := (tendsto_const_nhds (x := ‖x‖^2)).sub (h.pow 2)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero] at he
  refine he.congr fun c => ?_
  have hp := VolumeFlow.partition c (fourier x)
  rw [fourier.norm_map] at hp
  exact (eq_sub_of_add_eq hp).symm

theorem cdf_rise_of_ne_zero {x : Kin E} (hx : x ≠ 0) :
    ∃ c B : ℝ, 0 < B ∧ cdf x c < cdf x (c+B) := by
  obtain ⟨d,hd,hx'⟩ := exists_between (sq_pos_of_pos (norm_pos_iff.mpr hx))
  obtain ⟨c,hc⟩ := ((cdf_bot x).eventually (gt_mem_nhds hd)).exists
  obtain ⟨b,hb⟩ := ((cdf_top x).eventually (lt_mem_nhds hx')).exists
  have h := lt_trans hc hb
  have hcb : c < b := lt_of_not_ge fun he => h.not_ge (cdf_mono x he)
  exact ⟨c,b-c,sub_pos.mpr hcb,by rwa [add_sub_cancel]⟩

theorem cdf_rise {x : Kin E} (hx : ‖x‖ = 1) :
    ∃ c B : ℝ, 0 < B ∧ cdf x c < cdf x (c+B) :=
  cdf_rise_of_ne_zero (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))

theorem cdf_shift (x : Kin E) (c d : ℝ) :
    cdf (ArealFree.W 0 d x) c = cdf x (c-d) := by
  rw [cdf,← VolumeShift.shift_fourier,left_shift,LinearIsometryEquiv.norm_map,cdf]

theorem cdf_joint : Continuous (fun p : Kin E × ℝ => cdf p.1 p.2) := by
  have hc : Continuous (fun p : Kin E × ℝ => ((0:ℝ),-p.2,p.1)) :=
    continuous_const.prodMk (continuous_snd.neg.prodMk continuous_fst)
  have hh := fourier.continuous.comp (ArealFree.W_joint.comp hc)
  have h : Continuous (fun p : Kin E × ℝ => cdf (ArealFree.W 0 (-p.2) p.1) 0) :=
    ((left 0).continuous.comp hh).norm.pow 2
  simpa only [cdf_shift,zero_sub,neg_neg] using h

/-- The same perturbation estimate holds at every threshold. -/
theorem cdf_difference (x y : Kin E) (c : ℝ) :
    |cdf x c - cdf y c| ≤ (‖x‖+‖y‖) * ‖x-y‖ := by
  have hb (z : Kin E) : ‖left c (fourier z)‖ ≤ ‖z‖ :=
    (event_le measurableSet_Iic (fourier z)).trans_eq (fourier.norm_map z)
  rw [cdf,cdf,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul (add_le_add (hb x) (hb y)) ((abs_norm_sub_norm_le _ _).trans ?_)
    (abs_nonneg _) (by positivity)
  rw [← map_sub,← map_sub]
  exact hb _

theorem cdf_tendsto {ι : Type*} {l : Filter ι} {x : ι → Kin E} {y : Kin E}
    (hx : Tendsto x l (𝓝 y)) {c : ι → ℝ} {t : ℝ}
    (hy : Tendsto (fun i => cdf y (c i)) l (𝓝 t)) :
    Tendsto (fun i => cdf (x i) (c i)) l (𝓝 t) := by
  have hb := (hx.norm.add (tendsto_const_nhds (x := ‖y‖))).mul
    (tendsto_iff_norm_sub_tendsto_zero.mp hx)
  rw [mul_zero] at hb
  have he : Tendsto (fun i => cdf (x i) (c i) - cdf y (c i)) l (𝓝 0) :=
    squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact cdf_difference _ _ _) hb
  simpa only [sub_add_cancel,zero_add] using he.add hy

theorem cdf_escape {x : ℕ → Kin E} {y : Kin E} (hx : Tendsto x atTop (𝓝 y))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) (c : ℝ) :
    Tendsto (fun n => cdf (ArealFree.W 0 (d n) (x n)) c) atTop (𝓝 0) := by
  simp only [cdf_shift,sub_eq_add_neg]
  exact cdf_tendsto hx ((cdf_bot y).comp
    (tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp hd)))

theorem cdf_escape_bot {x : ℕ → Kin E} {y : Kin E} (hx : Tendsto x atTop (𝓝 y))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atBot) (c : ℝ) :
    Tendsto (fun n => cdf (ArealFree.W 0 (d n) (x n)) c) atTop (𝓝 (‖y‖^2)) := by
  simp only [cdf_shift,sub_eq_add_neg]
  exact cdf_tendsto hx ((cdf_top y).comp
    (tendsto_atTop_add_const_left _ c (tendsto_neg_atBot_atTop.comp hd)))

#print axioms cdf
#print axioms cdf_mono
#print axioms cdf_bot
#print axioms cdf_top
#print axioms cdf_rise_of_ne_zero
#print axioms cdf_rise
#print axioms cdf_shift
#print axioms cdf_joint
#print axioms cdf_difference
#print axioms cdf_tendsto
#print axioms cdf_escape
#print axioms cdf_escape_bot

end ADM.Gowdy.VolumeUVCdf
