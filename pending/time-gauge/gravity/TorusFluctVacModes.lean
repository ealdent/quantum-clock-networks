import TorusFluctVacMoment

/-! # Physical coefficients of the clipped position and momentum -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open MeasureTheory
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots rawQ rawP data)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open TorusAtlas.Clip (rawQ_cont rawP_cont bound_wave
  single_cont single_le pair_cont pair_le)

variable {m a d : ℝ} {F : Labels → Slots}

/-- The same bounds cover both quadratures. The shear scale may depend on ρ. -/
structure InputBound (F : Labels → Slots) (d m : ℝ) : Prop where
  cont : Continuous F
  shear : ∀ z g, |(F z).1 g| ≤ |d*m| * ‖z (.inl g)‖
  wave : ∀ z i, |envelope i * (F z).2 (site i) i.2.2| ≤
    |m * K i| * (‖z (.inr (site i,true))‖ + ‖z (.inr (site i,false))‖)

theorem inputQ (frame : ScaleTT.Frame) (hw : ∀ j, frame.width j = 1)
    (ρ : TorusQuantum.Width) (m : ℝ) :
    InputBound (rawQ frame ρ m) (Real.sqrt 2 / ρ.val) m := by
  refine ⟨(rawQ_cont frame ρ).comp (continuous_const.prodMk continuous_id),?_,?_⟩
  · intro z g
    simp only [rawQ,abs_mul]
    rw [show Real.sqrt 2 * m / ρ.val = Real.sqrt 2 / ρ.val * m by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  intro z i
  simp only [rawQ,hw,div_one,show envelope (idx (site i) 0) = envelope i from rfl,
    mul_div_cancel₀ _ (envelope_pos i).ne',abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · rw [abs_of_pos (K_pos i)]
    exact le_mul_of_one_le_right (abs_nonneg _) (K_ge_one i)
  split
  · exact (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
  · exact (Complex.abs_im_le_norm _).trans (norm_sub_le _ _)

theorem inputP (frame : ScaleTT.Frame) (hw : ∀ j, frame.width j = 1)
    (ρ : TorusQuantum.Width) (m : ℝ) :
    InputBound (rawP frame ρ m) (Real.sqrt 2 * ρ.val) m := by
  refine ⟨(rawP_cont frame ρ).comp (continuous_const.prodMk continuous_id),?_,?_⟩
  · intro z g
    simp only [rawP,mul_right_comm (Real.sqrt 2) m ρ.val,abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
  intro z i
  simp only [rawP,hw,mul_one,show envelope (idx (site i) 0) = envelope i from rfl,
    mul_div_cancel₀ _ (envelope_pos i).ne',abs_mul]
  refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · rw [abs_of_pos (K_pos i)]
    exact le_mul_of_one_le_right (abs_nonneg _) (K_ge_one i)
  split
  · exact (Complex.abs_im_le_norm _).trans (norm_add_le _ _)
  · rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (norm_sub_le _ _)

/-- A uniform square bound gives integrability and the corresponding mean cap. -/
private theorem capped_square {f : Labels → ℝ} (hc : Continuous f)
    {b : ℝ} (hb : ∀ z, |f z| ≤ b) :
    Integrable (fun z => f z ^ 2) (law AllMode) ∧
      (∫ z, f z ^ 2 ∂law AllMode) ≤ b ^ 2 := by
  have hs (z) : f z ^ 2 ≤ b ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
  have hi : Integrable (fun z => f z ^ 2) (law AllMode) :=
    (integrable_const (b ^ 2)).mono' (hc.pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs z)
  refine ⟨hi,?_⟩
  simpa using integral_mono hi (integrable_const (b ^ 2)) hs

theorem InputBound.shear_second (h : InputBound F d m) (ha : 0 < a) (g : Fin 5) :
    Integrable (fun z => (TorusAtlas.Clip.bound ha (F z)).1 g ^ 2) (law AllMode) ∧
      (∫ z, (TorusAtlas.Clip.bound ha (F z)).1 g ^ 2 ∂law AllMode) ≤ (d*m) ^ 2 := by
  have hc : Continuous (fun z => (TorusAtlas.Clip.bound ha (F z)).1 g) :=
    (single_cont _).comp ((continuous_apply g).comp h.cont.fst)
  have hi := (capped_square hc (b:=a) (fun _ => single_le ha _)).1
  obtain ⟨hl,el⟩ := label_second (.inl g)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ z : Labels, (d*m) ^ 2 * ‖z (.inl g)‖ ^ 2 ∂law AllMode := by
      refine integral_mono hi (hl.const_mul _) fun z => ?_
      have hh : |(TorusAtlas.Clip.bound ha (F z)).1 g| ≤ |d*m| * ‖z (.inl g)‖ :=
        (TorusAtlas.Clip.contract _ _ _).trans (h.shear z g)
      simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    _ = _ := by rw [integral_const_mul,el,mul_one]

def modeValue (ha : 0 < a) (F : Labels → Slots) (i : Index) (z : Labels) :=
  coefficient (TorusAtlas.Clip.bound ha (F z)).2 i

theorem InputBound.mode_cont (h : InputBound F d m) (ha : 0 < a) (i : Index) :
    Continuous (modeValue ha F i) :=
  continuous_const.mul ((continuous_apply i.2.2).comp
    ((pair_cont a).comp ((continuous_apply (site i)).comp h.cont.snd)))

theorem mode_cap (ha : 0 < a) (F : Labels → Slots) (i : Index) (z : Labels) :
    |modeValue ha F i z| ≤ envelope i * a := by
  rw [modeValue,coefficient,bound_wave,abs_mul,abs_of_pos (envelope_pos i)]
  exact mul_le_mul_of_nonneg_left (pair_le ha _ _) (envelope_pos i).le

theorem InputBound.mode_second (h : InputBound F d m) (ha : 0 < a) (hm : 0 < m) (i : Index) :
    (∫ z, modeValue ha F i z ^ 2 ∂law AllMode) ≤
      K i ^ 2 * (envelope i ^ ((1:ℝ)/5) * clipScale a * m ^ ((9:ℝ)/5)) := by
  obtain ⟨hi,he⟩ := capped_square (h.mode_cont ha i) (mode_cap ha F i)
  have hk := K_pos i
  refine le_trans (interpolate_second i (mul_pos hm hk) ha
    (integral_nonneg fun _ => sq_nonneg _) ?_ he) ?_
  case refine_2 =>
    rw [Real.mul_rpow hm.le hk.le,← mul_assoc,mul_comm (K i ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (envelope_pos _).le _) (clipScale_nonneg ha))
      (Real.rpow_nonneg hm.le _))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (K_ge_one i) (by norm_num)
  refine pair_second hi (.inr (site i,true)) (.inr (site i,false)) (m * K i) fun z => ?_
  refine le_trans ?_ (h.wave z i)
  rw [modeValue,coefficient,bound_wave,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (TorusAtlas.Clip.contract _ _ _) (abs_nonneg _)

#print axioms inputQ
#print axioms inputP
#print axioms InputBound.shear_second
#print axioms InputBound.mode_second
end ADM.Quantum.Osgood.Noise
