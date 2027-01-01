import GowdyDefectTests

/-! # Weak limits on every slice and on spacetime rectangles -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


open MeasureTheory
open scoped Interval

/-- Spatially smeared values also converge when the time of observation moves. -/
structure Weak (f : ℕ → Field) (g : Field) : Prop where
  src : ∀ n, ContinuousOn (f n) halfPlane
  dst : ContinuousOn g halfPlane
  tested : ∀ {w : Field}, Smooth1 w → ∀ (a b : ℝ) {t : ℝ}, 0 < t →
    Tendsto (fun y : ℕ × ℝ => test a b w (f y.1) y.2) (clock t) (𝓝 (test a b w g t))

variable {a b s t : ℝ} {w g G : Field} {f F : ℕ → Field}

theorem Weak.slice (h : Weak f g) (hw : Smooth1 w) (a b : ℝ) (ht : 0 < t) :
    Tendsto (fun n => ∫ x in a..b, w (t,x)*f n (t,x)) atTop
      (𝓝 (∫ x in a..b, w (t,x)*g (t,x))) :=
  (h.tested hw a b ht).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem Weak.uniform (h : Weak f g) (hw : Smooth1 w) (a b : ℝ) (hs : 0 < s) (ht : 0 < t) :
    TendstoUniformlyOn (fun n => test a b w (f n)) (test a b w g) atTop (uIcc s t) := by
  have hc := integrated_cont (hw.cont.mul h.dst) a b
  have hl : TendstoLocallyUniformlyOn (fun n => test a b w (f n)) (test a b w g)
      atTop (Ioi 0) := by
    rw [isOpen_Ioi.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro u hu
    exact (((hc.continuousAt (Ioi_mem_nhds hu)).tendsto.comp tendsto_snd).prodMk_nhds
      (h.tested hw a b hu)).mono_right (nhds_le_uniformity _)
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mp hl _
    (fun _ hu => time_pos hs ht hu) isCompact_uIcc

theorem Weak.spacetime (h : Weak f g) (hw : Smooth1 w) (a b : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => ∫ u in s..t, ∫ x in a..b, w (u,x)*f n (u,x)) atTop
      (𝓝 (∫ u in s..t, ∫ x in a..b, w (u,x)*g (u,x))) := by
  have hi : uIcc s t ⊆ Ioi 0 := fun _ hu => time_pos hs ht hu
  exact compact_integral (F:=fun n => test a b w (f n)) (G:=test a b w g)
    isOpen_Ioi hi (Eventually.of_forall fun n =>
      ((integrated_cont (hw.cont.mul (h.src n)) a b).mono hi).intervalIntegrable)
    (integrated_cont (hw.cont.mul h.dst) a b) (fun _ hu => h.tested hw a b hu)

theorem Weak.strong (hf : ∀ n, ContinuousOn (f n) halfPlane)
    (hg : ContinuousOn g halfPlane)
    (h : ∀ z : Point, 0 < z.1 → Tendsto (fun y : Sample => f y.1 y.2) (near z) (𝓝 (g z))) :
    Weak f g := ⟨hf,hg,fun hw a b _ => test_joint hf hg h hw.cont a b⟩

theorem Weak.fixed (hg : ContinuousOn g halfPlane) : Weak (fun _ => g) g :=
  .strong (fun _ => hg) hg (fun z hz => (at_half hg z hz).tendsto.comp (at_point z))

theorem test_sub (hw : Smooth1 w) (hg : ContinuousOn g halfPlane) (hG : ContinuousOn G halfPlane)
    (a b : ℝ) (ht : 0 < t) :
    test a b w (g-G) t = test a b w g t - test a b w G t := by
  unfold test integrated
  rw [mul_sub]
  exact intervalIntegral.integral_sub ((spatial (hw.cont.mul hg) ht).intervalIntegrable a b)
    ((spatial (hw.cont.mul hG) ht).intervalIntegrable a b)

theorem Weak.sub (h : Weak f g) (H : Weak F G) :
    Weak (fun n => f n - F n) (g-G) := by
  refine ⟨fun n => (h.src n).sub (H.src n),h.dst.sub H.dst,?_⟩
  intro w hw a b t ht
  rw [test_sub hw h.dst H.dst _ _ ht]
  refine ((h.tested hw a b ht).sub (H.tested hw a b ht)).congr' ?_
  filter_upwards [clock_pos ht] with y hy
  exact (test_sub hw (h.src y.1) (H.src y.1) _ _ hy).symm

theorem Weak.congr (h : Weak f g)
    (hf : ∀ n, EqOn (f n) (F n) halfPlane) (hg : EqOn g G halfPlane) :
    Weak F G := by
  refine ⟨fun n => (h.src n).congr (hf n).symm,h.dst.congr hg.symm,?_⟩
  intro w hw a b t ht
  have he : ∀ {u v : Field}, EqOn u v halfPlane → ∀ {r}, 0 < r →
      test a b w u r = test a b w v r := by
    intro u v huv r hr
    exact intervalIntegral.integral_congr fun x _ => congrArg (w (r,x)*·) (huv (x:=(r,x)) hr)
  rw [← he hg ht]
  refine (h.tested hw a b ht).congr' ?_
  filter_upwards [clock_pos ht] with y hy
  exact he (hf y.1) hy

theorem parts (hw : Smooth1 w) (hg : Smooth1 g) (a b : ℝ) (ht : 0 < t) :
    test a b w (dx g) t = w (t,b)*g (t,b) - w (t,a)*g (t,a) - test a b (dx w) g t := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=fun x => w (t,x)) (v:=fun x => g (t,x))
    (u':=fun x => dx w (t,x)) (v':=fun x => dx g (t,x))
    (fun x _ => hw.x (t,x) ht) (fun x _ => hg.x (t,x) ht)
    ((spatial hw.dx_cont ht).intervalIntegrable a b)
    ((spatial hg.dx_cont ht).intervalIntegrable a b)

theorem Weak.derivative (hf : ∀ n, Smooth1 (f n)) (hg : Smooth1 g)
    (h : ∀ z : Point, 0 < z.1 → Tendsto (fun y : Sample => f y.1 y.2) (near z) (𝓝 (g z))) :
    Weak (fun n => dx (f n)) (dx g) := by
  refine ⟨fun n => (hf n).dx_cont,hg.dx_cont,?_⟩
  intro w hw a b t ht
  rw [parts hw hg _ _ ht]
  have hb (x : ℝ) : Tendsto (fun y : ℕ × ℝ => w (y.2,x)*f y.1 (y.2,x))
      (clock t) (𝓝 (w (t,x)*g (t,x))) :=
    ((at_half hw.cont (t,x) ht).tendsto.comp (tendsto_snd.prodMk_nhds
      tendsto_const_nhds)).mul (sampled h ht x)
  refine (((hb b).sub (hb a)).sub (test_joint (fun n => (hf n).cont) hg.cont h
    hw.dx_cont a b ht)).congr' ?_
  filter_upwards [clock_pos ht] with y hy
  exact (parts hw (hf y.1) _ _ hy).symm

#print axioms Weak.derivative
#print axioms Weak.spacetime
#print axioms Weak.uniform

end ADM.Gowdy.Defect
