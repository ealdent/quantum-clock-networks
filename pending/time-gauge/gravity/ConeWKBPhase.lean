import ConeWKBSafe

/-! # Exact variation after multiplication by the volume phase -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open KG Set MeasureTheory
set_option maxHeartbeats 900000

def rate (M c : ℝ) : ℂ := Complex.I * ((M*c:ℝ):ℂ)

theorem phase_c2 (M c : ℝ) : ContDiff ℝ 2 (phase M c) := by
  unfold phase
  have h : ContDiff ℝ 2 (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.mul (h.sub contDiff_const)).cexp

theorem phase_deriv (M c t : ℝ) : HasDerivAt (phase M c) (phase M c t * rate M c) t := by
  simpa only [Complex.ofReal_one, mul_one, phase, rate] using
    ((((hasDerivAt_id' t).ofReal_comp.sub_const 1).const_mul
      (Complex.I * ((M*c:ℝ):ℂ))).cexp)

variable {f : Field}

theorem approx_c2 (M c : ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (approx M c f) :=
  ((phase_c2 M c).comp contDiff_fst).mul hf

theorem approx_dt (M c : ℝ) (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    dt (approx M c f) (t,x) =
      phase M c t * (rate M c * f (t,x) + dt f (t,x)) := by
  have h := ((phase_deriv M c t).mul (has_dt hf t x)).deriv
  unfold dt approx
  simp only [dt] at h
  exact h.trans (by ring)

theorem approx_dtt (M c : ℝ) (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    dt (dt (approx M c f)) (t,x) = phase M c t *
      (-(((M*c:ℝ):ℂ)^2) * f (t,x) + 2 * rate M c * dt f (t,x) + dt (dt f) (t,x)) := by
  have h := ((phase_deriv M c t).mul
    (((has_dt hf t x).const_mul (rate M c)).add (has_dtt hf t x))).deriv
  change deriv (fun u => dt (approx M c f) (u,x)) t = _
  simp_rw [approx_dt M c hf]
  refine h.trans ?_
  have hr : rate M c ^ 2 = -(((M*c:ℝ):ℂ)^2) := by
    rw [rate,mul_pow,Complex.I_sq,neg_one_mul]
  rw [← hr, Pi.add_apply]
  ring

theorem approx_dx (M c : ℝ) (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    dx (approx M c f) (t,x) = phase M c t * dx f (t,x) :=
  ((has_dx hf t x).const_mul (phase M c t)).deriv

theorem approx_dxx (M c : ℝ) (hf : ContDiff ℝ 2 f) (t x : ℝ) :
    dx (dx (approx M c f)) (t,x) = phase M c t * dx (dx f) (t,x) := by
  change deriv (fun y => dx (approx M c f) (t,y)) x = _
  simp_rw [approx_dx M c hf]
  exact ((has_dxx hf t x).const_mul (phase M c t)).deriv

theorem sub_dt {g : Field} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t x : ℝ) :
    dt (f-g) (t,x) = dt f (t,x) - dt g (t,x) :=
  ((has_dt hf t x).sub (has_dt hg t x)).deriv

theorem sub_dtt {g : Field} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t x : ℝ) :
    dt (dt (f-g)) (t,x) = dt (dt f) (t,x) - dt (dt g) (t,x) := by
  change deriv (fun u => dt (f-g) (u,x)) t = _
  simp_rw [sub_dt hf hg]
  exact ((has_dtt hf t x).sub (has_dtt hg t x)).deriv

theorem sub_dxx {g : Field} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t x : ℝ) :
    dx (dx (f-g)) (t,x) = dx (dx f) (t,x) - dx (dx g) (t,x) := by
  have h (y : ℝ) : dx (f-g) (t,y) = dx f (t,y) - dx g (t,y) :=
    ((has_dx hf t y).sub (has_dx hg t y)).deriv
  change deriv (fun y => dx (f-g) (t,y)) x = _
  simp_rw [h]
  exact ((has_dxx hf t x).sub (has_dxx hg t x)).deriv

#print axioms phase_deriv
#print axioms approx_dtt
#print axioms approx_dxx
end ADM.Cone.Volume.WKB
