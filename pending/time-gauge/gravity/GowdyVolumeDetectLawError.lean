import GowdyVolumeDetectLawStep

/-! # Approximation of momentum translations by half-line events

The error inside a fixed window is controlled by the mesh and the
translation length. Outside the window only the two endpoint tails
enter the estimate. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetectLaw
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run mass mass_antitone run_zero run_cancel)
open ArealFourier (fourier)
open ArealWindow (event_ae event_inner event_le event_idem)
open VolumeTight (TightPosition)
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x : Kin E} {a b t p R M d : ℝ}

private theorem phase_lip (a b : ℝ) : ‖phase a - phase b‖ ≤ |a-b| := by
  have he : phase a - phase b = (phase (a-b) - 1) * phase b := by
    rw [sub_mul,one_mul,← Weyl.phase_add,sub_add_cancel]
  rw [he,norm_mul,Weyl.phase_norm,mul_one]
  exact VolumeDetect.phase_upper _

private theorem stair_increment (p l h : ℝ) (n : ℕ) (x : Kin E) :
    ∀ᵐ q : ℝ, fourier (stair p l h (n+1) x) q =
      fourier (stair p l h n x) q + phase (-p * node l h n) •
        ((Iic (node l h (n+1))).indicator (⇑(fourier x)) q -
         (Iic (node l h n)).indicator (⇑(fourier x)) q) := by
  rw [stair,map_add,map_smul,map_sub,half_fourier,half_fourier]
  let y := left (node l h (n+1)) (fourier x)
  let z := left (node l h n) (fourier x)
  let w := phase (-p * node l h n)
  filter_upwards [Lp.coeFn_add (fourier (stair p l h n x)) (w • (y-z)),
    Lp.coeFn_smul w (y-z),Lp.coeFn_sub y z,
    event_ae (measurableSet_Iic (a := node l h (n+1))) (fourier x),
    event_ae (measurableSet_Iic (a := node l h n)) (fourier x)] with q ha hb hc hd he
  simp only [y,z,w,left] at ha hb hc
  unfold left
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,hc,Pi.sub_apply,hd,he]

private theorem stair_point (p l : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (x : Kin E) :
    ∀ᵐ q : ℝ, if q ∈ Ioc l (node l h n) then
      ‖phase (-p*q) • fourier x q - fourier (stair p l h n x) q‖ ≤
        |p| *h*‖fourier x q‖
    else fourier (stair p l h n x) q = 0 := by
  induction n with
  | zero =>
    simp only [node_zero,Ioc_self,notMem_empty,if_false,stair,map_zero]
    exact Lp.coeFn_zero E 2 (volume : Measure ℝ)
  | succ n ih =>
    filter_upwards [ih,stair_increment p l h n x] with q hi he
    have hl : l ≤ node l h n := le_add_of_nonneg_right (by positivity)
    have hs : node l h n ≤ node l h (n+1) := by rw [node_succ]; exact le_add_of_nonneg_right hh
    rw [he]
    by_cases ha : q ≤ node l h n
    · rw [indicator_of_mem (mem_Iic.mpr (ha.trans hs)),indicator_of_mem (mem_Iic.mpr ha),
        sub_self,smul_zero,add_zero]
      simpa only [mem_Ioc,ha,ha.trans hs,and_true] using hi
    rw [indicator_of_notMem (show q ∉ Iic (node l h n) from ha),sub_zero]
    rw [if_neg (fun hu => ha hu.2)] at hi
    rw [hi,zero_add]
    by_cases hb : q ≤ node l h (n+1)
    · have hq := lt_of_not_ge ha
      rw [if_pos (mem_Ioc.mpr ⟨hl.trans_lt hq,hb⟩),indicator_of_mem (mem_Iic.mpr hb),
        ← sub_smul,norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine (phase_lip _ _).trans ?_
      rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hq.le)]
      rw [node_succ] at hb
      exact mul_le_mul_of_nonneg_left (by linarith only [hb]) (abs_nonneg _)
    rw [if_neg (fun hu => hb hu.2),indicator_of_notMem (show q ∉ Iic (node l h (n+1)) from hb),
      smul_zero]

private theorem stair_mid (p l : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (x : Kin E) :
    ‖ArealWindow.event (measurableSet_Ioc (a := l) (b := node l h n)) (fourier (shift p x)) -
       fourier (stair p l h n x)‖ ≤ |p| *h*‖x‖ := by
  rw [← fourier.norm_map x]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let hs := measurableSet_Ioc (a := l) (b := node l h n)
  filter_upwards [stair_point p l hh n x,ArealFourier.fourier_shift_ae p x,
    Lp.coeFn_sub (ArealWindow.event hs (fourier (shift p x))) (fourier (stair p l h n x)),
    event_ae hs (fourier (shift p x))] with q hi hf he hg
  rw [he,Pi.sub_apply,hg]
  by_cases hq : q ∈ Ioc l (node l h n)
  · rw [indicator_of_mem hq,hf]
    rwa [if_pos hq] at hi
  rw [if_neg hq] at hi
  rw [indicator_of_notMem hq,hi,sub_zero,norm_zero]
  positivity

omit [CompleteSpace E] in
private theorem window {l r : ℝ} (hlr : l ≤ r) (x : Kin E) :
    x - ArealWindow.event (measurableSet_Ioc (a := l) (b := r)) x = left l x + right r x := by
  apply Lp.ext
  unfold left right
  filter_upwards [Lp.coeFn_sub x (ArealWindow.event (measurableSet_Ioc (a := l) (b := r)) x),
    Lp.coeFn_add (ArealWindow.event (measurableSet_Iic (a := l)) x)
      (ArealWindow.event (measurableSet_Ioi (a := r)) x),
    event_ae (measurableSet_Ioc (a := l) (b := r)) x,
    event_ae (measurableSet_Iic (a := l)) x,event_ae (measurableSet_Ioi (a := r)) x]
    with q hs ha ho hl hr
  rw [hs,Pi.sub_apply,ha,Pi.add_apply,ho,hl,hr]
  rcases le_or_gt q l with hq|hq
  · simp [hq,not_lt.mpr hq,not_lt.mpr (hq.trans hlr)]
  rcases le_or_gt q r with ht|ht
  · simp [hq,ht,not_le.mpr hq,not_lt.mpr ht]
  simp [ht,not_le.mpr hq,not_le.mpr ht]

theorem stair_error (p l : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (x : Kin E) :
    ‖shift p x - stair p l h n x‖ ≤ ‖left l (fourier x)‖ +
      ‖right (node l h n) (fourier x)‖ + |p| *h*‖x‖ := by
  have he : l ≤ node l h n := le_add_of_nonneg_right (by positivity)
  rw [← fourier.norm_map (shift p x - stair p l h n x),map_sub]
  let hs := measurableSet_Ioc (a := l) (b := node l h n)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ArealWindow.event hs (fourier (shift p x))) _).trans
    (add_le_add ?_ (stair_mid p l hh n x))
  rw [window he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_of_sq_le_sq (VolumeDetect.position_shift p x measurableSet_Iic).le (norm_nonneg _)
  exact le_of_sq_le_sq (VolumeDetect.position_shift p x measurableSet_Ioi).le (norm_nonneg _)

#print axioms stair_error

end ADM.Gowdy.VolumeDetectLaw
