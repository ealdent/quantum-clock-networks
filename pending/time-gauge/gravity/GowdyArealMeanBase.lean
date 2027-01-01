import GowdyCauchySymplectic
import GowdyGeometryHomogeneous
import GowdyOrbitFourierComplete

/-! # The two spatial means of a regular periodic solution

Pairing conservation against the solutions 1 and log T determines both
means without interchanging a time derivative and a spatial integral. -/

noncomputable section
namespace ADM.Gowdy.ArealMean
open Real Back Cauchy
open OrbitFourier (mean)
set_option maxHeartbeats 760000

variable {s t : ℝ} {d e : Data} {f : Wave}

/-- Mean position on the circle at areal time t. -/
def m (f : Wave) (t : ℝ) : ℝ := mean (fun x => f.field (t,x))

/-- Mean canonical momentum, including the time factor. -/
def v (f : Wave) (t : ℝ) : ℝ := mean (fun x => t * dt f.field (t,x))

theorem mean_const (a : ℝ) : mean (fun _ => a) = a := by
  rw [mean,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    mul_div_cancel_left₀ _ two_pi_pos.ne']

theorem coordinates_trace (h : Trace d s f.field) :
    m f s = mean d.g ∧ v f s = mean d.p :=
  ⟨congrArg mean (funext fun x => (h x).1),congrArg mean (funext fun x => (h x).2)⟩

theorem constant_trace {u : ℝ → ℝ}
    (h : ∀ x, f.field (s,x) = log s ∧ s * dt f.field (s,x) = u x) :
    m f s = log s ∧ v f s = mean u :=
  ⟨(congrArg mean (funext fun x => (h x).1)).trans (mean_const _),
    congrArg mean (funext fun x => (h x).2)⟩

/-- Spatially constant solution with prescribed coordinates at t = 1. -/
def basic (a b : ℝ) : Wave :=
  ⟨homogeneous a b, homogeneous_smooth a b, homogeneous_solves a b, fun _ _ _ => rfl⟩

theorem pairing_basic (a b : ℝ) (f : Wave) (ht : 0 < t) :
    pairing (basic a b) f t / (2*π) = (a + b * log t) * v f t - b * m f t := by
  have he : pairing (basic a b) f t =
      ∫ x in 0..2*π, (a + b * log t) * (t * dt f.field (t,x)) - b * f.field (t,x) := by
    apply intervalIntegral.integral_congr
    intro x _
    change t * (homogeneous a b (t,x) * dt f.field (t,x) -
      dt (homogeneous a b) (t,x) * f.field (t,x)) = _
    rw [homogeneous_t a b (t,x) ht,homogeneous]
    dsimp
    field_simp
  have hc : Continuous (fun x => t * dt f.field (t,x)) := (snapshot f.smooth ht).p1.continuous
  have hg : Continuous (fun x => f.field (t,x)) := (snapshot f.smooth ht).g2.continuous
  rw [he,intervalIntegral.integral_sub ((continuous_const.mul hc).intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _)]
  unfold v m mean
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem v_eq (f : Wave) (hs : 0 < s) (ht : 0 < t) : v f t = v f s := by
  have h := congrArg (fun r => r / (2*π)) (pairing_conserved (basic 1 0) f hs ht)
  simpa only [pairing_basic 1 0 f ht,pairing_basic 1 0 f hs,zero_mul,add_zero,
    one_mul,sub_zero] using h

theorem m_eq (f : Wave) (hs : 0 < s) (ht : 0 < t) :
    m f t = m f s + v f s * log (t/s) := by
  have h := congrArg (fun r => r / (2*π)) (pairing_conserved (basic 0 1) f hs ht)
  dsimp only at h
  rw [pairing_basic 0 1 f ht,pairing_basic 0 1 f hs,v_eq f hs ht] at h
  rw [log_div ht.ne' hs.ne']
  linear_combination -h

theorem constant_evolution {u : ℝ → ℝ}
    (h : ∀ x, f.field (s,x) = log s ∧ s * dt f.field (s,x) = u x)
    (hs : 0 < s) (ht : 0 < t) :
    m f t = log s + mean u * log (t/s) ∧ v f t = mean u := by
  obtain ⟨hm,hv⟩ := constant_trace h
  rw [m_eq f hs ht,v_eq f hs ht,hm,hv]
  exact ⟨rfl,rfl⟩

theorem flow_means (hd : d.Circle) (hs : 0 < s) (ht : 0 < t) :
    mean (d.flow hs ht).g = mean d.g + mean d.p * log (t/s) ∧
      mean (d.flow hs ht).p = mean d.p := by
  let F := Data.toWave hd hs
  obtain ⟨hg,hp⟩ := coordinates_trace (f := F) (d.solution_initial hs)
  obtain ⟨hg',hp'⟩ := coordinates_trace (f := F) (d.flow_trace hs ht)
  rw [← hg',← hp',m_eq F hs ht,v_eq F hs ht,hg,hp]
  exact ⟨rfl,rfl⟩

#print axioms m
#print axioms v
#print axioms mean_const
#print axioms coordinates_trace
#print axioms constant_trace
#print axioms basic
#print axioms pairing_basic
#print axioms v_eq
#print axioms m_eq
#print axioms constant_evolution
#print axioms flow_means

end ADM.Gowdy.ArealMean
