import GowdyGeometry
import GowdyModeCircle

/-! # Exact harmonic pairs and their derivatives in areal time -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


structure Pair (k : ℝ) where
  c : Mode k
  s : Mode k

namespace Pair

variable {l k t : ℝ} (f : Pair k)

def q := f.c.shape f.s
def p := f.c.moment f.s
def u := f.c.gradient f.s
def v := f.c.momentGradient f.s
def G := f.c.pairGamma f.s 0 0

theorem q_eq : f.q = f.c.pairPhi f.s 0 0 := by
  ext z
  simp [Mode.pairPhi,q]

theorem regular : Regular f.q := f.q_eq ▸ f.c.pairPhi_regular f.s 0 0

theorem greg : Regular f.G := f.c.pairGamma_regular f.s 0 0

theorem solves : Reduced f.q f.G := by
  rw [f.q_eq]
  exact f.c.pairReduced f.s 0 0 0

theorem qt (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => f.q (s,x)) (f.p (t,x)/t) t := f.c.shape_t f.s ht x

theorem qx (t x : ℝ) :
    HasDerivAt (fun y => f.q (t,y)) (f.u (t,x)) x := f.c.shape_x f.s t x

theorem pt (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => f.p (s,x)) (-k^2*t*f.q (t,x)) t := f.c.moment_t f.s ht x

theorem px (t x : ℝ) :
    HasDerivAt (fun y => f.p (t,y)) (f.v (t,x)) x := f.c.moment_x f.s t x

theorem ux (t x : ℝ) :
    HasDerivAt (fun y => f.u (t,y)) (-k^2*f.q (t,x)) x := f.c.gradient_x f.s t x

theorem ut (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => f.u (s,x)) (f.v (t,x)/t) t := by
  convert (((f.s.dq ht).mul_const (Real.cos (k*x))).sub
    ((f.c.dq ht).mul_const (Real.sin (k*x)))).const_mul k using 1
  unfold v Mode.momentGradient
  ring

theorem vt (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => f.v (s,x)) (-k^2*t*f.u (t,x)) t := by
  convert (((f.s.dp ht).mul_const (Real.cos (k*x))).sub
    ((f.c.dp ht).mul_const (Real.sin (k*x)))).const_mul k using 1
  unfold u Mode.gradient
  ring

theorem vx (t x : ℝ) :
    HasDerivAt (fun y => f.v (t,y)) (-k^2*f.p (t,x)) x := by
  have h := (hasDerivAt_id' x).const_mul k
  convert ((h.cos.const_mul (f.s.p t)).sub (h.sin.const_mul (f.c.p t))).const_mul k using 1
  unfold p Mode.moment
  ring

theorem smooth (z : ℝ × ℝ) (hz : 0 < z.1) :
    ContDiffAt ℝ ∞ f.q z ∧ ContDiffAt ℝ ∞ f.p z ∧
    ContDiffAt ℝ ∞ f.u z ∧ ContDiffAt ℝ ∞ f.v z := by
  have ht : Ioi 0 ∈ 𝓝 z.1 := isOpen_Ioi.mem_nhds hz
  have hq := f.c.smooth.1.contDiffAt ht
  have hp := f.c.smooth.2.contDiffAt ht
  have hr := f.s.smooth.1.contDiffAt ht
  have hs := f.s.smooth.2.contDiffAt ht
  unfold q p u v Mode.shape Mode.moment Mode.gradient Mode.momentGradient
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩


theorem dt_q (ht : 0 < t) (x : ℝ) : dt f.q (t,x) = f.p (t,x)/t := (f.qt ht x).deriv
theorem dx_q (t x : ℝ) : dx f.q (t,x) = f.u (t,x) := (f.qx t x).deriv

theorem periodic {n : ℕ} (g : Pair (n:ℝ)) (t x : ℝ) :
    g.q (t,x+2*Real.pi) = g.q (t,x) ∧ g.p (t,x+2*Real.pi) = g.p (t,x) ∧
    g.u (t,x+2*Real.pi) = g.u (t,x) ∧ g.v (t,x+2*Real.pi) = g.v (t,x) := by
  simp [q,p,u,v,Mode.shape,Mode.moment,Mode.gradient,Mode.momentGradient,mul_add,
    Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi]

#print axioms solves
#print axioms smooth
#print axioms periodic

end Pair

end ADM.Gowdy.Defect
