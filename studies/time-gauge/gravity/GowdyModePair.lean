import GowdyModeReduced

/-! # The full real cosine and sine pair at a single frequency

The reduced fields are first constructed on the spatial universal
cover. Their obstruction to periodicity is a conserved Wronskian. -/
noncomputable section
namespace ADM.Gowdy.Mode
open scoped ContDiff
set_option maxHeartbeats 1050000

variable {k t : ℝ} (m n : Mode k)

def shape (z : ℝ × ℝ) := m.q z.1 * Real.cos (k*z.2) + n.q z.1 * Real.sin (k*z.2)

def moment (z : ℝ × ℝ) := m.p z.1 * Real.cos (k*z.2) + n.p z.1 * Real.sin (k*z.2)

def gradient (z : ℝ × ℝ) := k * (n.q z.1 * Real.cos (k*z.2) - m.q z.1 * Real.sin (k*z.2))

def momentGradient (z : ℝ × ℝ) :=
  k * (n.p z.1 * Real.cos (k*z.2) - m.p z.1 * Real.sin (k*z.2))

def angular : ℝ := m.q 1 * n.p 1 - m.p 1 * n.q 1

def pairPhi (a b : ℝ) : Field := fun z => a + b * Real.log z.1 + m.shape n z

def pairGamma (b d : ℝ) : Field := fun z =>
  m.drift b d z.1 + n.drift 0 0 z.1 + b * m.shape n z +
    m.moment n z * m.shape n z / 2 - k * m.angular n * z.2 / 2

theorem shape_t (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => m.shape n (s,x)) (m.moment n (t,x) / t) t := by
  convert ((m.dq ht).mul_const (Real.cos (k*x))).add
    ((n.dq ht).mul_const (Real.sin (k*x))) using 1
  unfold moment
  ring

theorem moment_t (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => m.moment n (s,x)) (-k^2 * t * m.shape n (t,x)) t := by
  convert ((m.dp ht).mul_const (Real.cos (k*x))).add
    ((n.dp ht).mul_const (Real.sin (k*x))) using 1
  unfold shape
  ring

theorem shape_x (t x : ℝ) :
    HasDerivAt (fun y => m.shape n (t,y)) (m.gradient n (t,x)) x := by
  have h := (hasDerivAt_id' x).const_mul k
  convert (h.cos.const_mul (m.q t)).add (h.sin.const_mul (n.q t)) using 1
  unfold gradient
  ring

theorem moment_x (t x : ℝ) :
    HasDerivAt (fun y => m.moment n (t,y)) (m.momentGradient n (t,x)) x := by
  have h := (hasDerivAt_id' x).const_mul k
  convert (h.cos.const_mul (m.p t)).add (h.sin.const_mul (n.p t)) using 1
  unfold momentGradient
  ring

theorem gradient_x (t x : ℝ) :
    HasDerivAt (fun y => m.gradient n (t,y)) (-k^2 * m.shape n (t,x)) x := by
  have h := (hasDerivAt_id' x).const_mul k
  convert ((h.cos.const_mul (n.q t)).sub (h.sin.const_mul (m.q t))).const_mul k using 1
  unfold shape
  ring

theorem gradient_sq (t x : ℝ) :
    m.gradient n (t,x)^2 = k^2 * (m.q t^2 + n.q t^2 - m.shape n (t,x)^2) := by
  simp only [gradient, shape]
  linear_combination k^2 * (m.q t^2 + n.q t^2) * Real.sin_sq_add_cos_sq (k*x)

theorem gradient_angular (ht : 0 < t) (x : ℝ) :
    m.shape n (t,x) * m.momentGradient n (t,x) -
      m.moment n (t,x) * m.gradient n (t,x) = k * m.angular n := by
  unfold angular
  rw [← m.wronskian n ht]
  simp only [shape, moment, gradient, momentGradient]
  linear_combination k * (m.q t * n.p t - m.p t * n.q t) * Real.sin_sq_add_cos_sq (k*x)

theorem pairPhi_regular (a b : ℝ) : Regular (m.pairPhi n a b) := by
  refine regular_of_c2 ?_
  intro z hz
  have hq : ContDiffAt ℝ 2 m.q z.1 :=
    (m.smooth.1.contDiffAt (isOpen_Ioi.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hr : ContDiffAt ℝ 2 n.q z.1 :=
    (n.smooth.1.contDiffAt (isOpen_Ioi.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hl : ContDiffAt ℝ 2 Real.log z.1 := Real.contDiffAt_log.mpr hz.ne'
  unfold pairPhi shape
  fun_prop

theorem pairGamma_regular (b d : ℝ) : Regular (m.pairGamma n b d) := by
  refine regular_of_c2 ?_
  intro z hz
  have hq : ContDiffAt ℝ 2 m.q z.1 :=
    (m.smooth.1.contDiffAt (isOpen_Ioi.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hr : ContDiffAt ℝ 2 n.q z.1 :=
    (n.smooth.1.contDiffAt (isOpen_Ioi.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hp : ContDiffAt ℝ 2 m.p z.1 :=
    (m.smooth.2.contDiffAt (isOpen_Ioi.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hs : ContDiffAt ℝ 2 n.p z.1 :=
    (n.smooth.2.contDiffAt (isOpen_Ioi.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hl : ContDiffAt ℝ 2 Real.log z.1 := Real.contDiffAt_log.mpr hz.ne'
  unfold pairGamma drift shape moment
  fun_prop

#print axioms gradient_sq
#print axioms gradient_angular
#print axioms pairPhi_regular
#print axioms pairGamma_regular
end ADM.Gowdy.Mode
