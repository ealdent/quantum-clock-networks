import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact analytic solutions of the normalized scalar mode equation

The independent variable is real and the amplitude is complex. The
equation at the origin is singular. Its regular solutions can differ
already in the cubic coefficient while agreeing through degree two.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 550000

def A (d : ℂ) (z : ℝ) : ℂ := Real.cos z + d * Real.sin z

def B (d : ℂ) (z : ℝ) : ℂ := d * Real.cos z - Real.sin z

def u (d : ℂ) (z : ℝ) : ℂ := A d z - z * B d z

def y (d : ℂ) (z : ℝ) : ℂ := (z:ℂ)^2 * A d z / u d z

def SolvesAt (Y : ℝ → ℂ) (z : ℝ) : Prop :=
  DifferentiableAt ℝ Y z ∧ 3 * Y z - z * deriv Y z = (z:ℂ)^2 + (Y z)^2

def cubic (Y : ℝ → ℂ) (z : ℝ) : ℂ := (Y z - (z:ℂ)^2) / (z:ℂ)^3

variable (d : ℂ) (z : ℝ)

theorem u_formula : u d z =
    (Real.cos z + (z:ℂ)*Real.sin z) + d * (Real.sin z - (z:ℂ)*Real.cos z) := by
  unfold u A B
  ring

@[simp] theorem u_zero : u d 0 = 1 := by simp [u, A]
@[simp] theorem y_zero : y d 0 = 0 := by simp [y]

theorem dz : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 z := by
  simpa only [Complex.ofReal_one] using (hasDerivAt_id' z).ofReal_comp

theorem dA : HasDerivAt (A d) (B d z) z := by
  convert (Real.hasDerivAt_cos z).ofReal_comp.add
    ((Real.hasDerivAt_sin z).ofReal_comp.const_mul d) using 1
  rw [B, Complex.ofReal_neg]
  ring

theorem dB : HasDerivAt (B d) (-A d z) z := by
  convert ((Real.hasDerivAt_cos z).ofReal_comp.const_mul d).sub
    (Real.hasDerivAt_sin z).ofReal_comp using 1
  rw [A, Complex.ofReal_neg]
  ring

theorem du : HasDerivAt (u d) ((z:ℂ) * A d z) z := by
  convert (dA d z).sub ((dz z).mul (dB d z)) using 1
  ring

theorem dy (h : u d z ≠ 0) : HasDerivAt (y d)
    (((2*z*A d z + (z:ℂ)^2*B d z)*u d z - (z:ℂ)^2*A d z*(z*A d z)) / (u d z)^2) z := by
  convert (((dz z).pow 2).mul (dA d z)).div (du d z) h using 1
  norm_num

theorem analytic_y (h : u d z ≠ 0) : AnalyticAt ℝ (y d) z := by
  have e : AnalyticAt ℝ (fun x : ℝ => (x:ℂ)) z := Complex.ofRealCLM.analyticAt z
  have s : AnalyticAt ℝ (fun x : ℝ => (Real.sin x:ℂ)) z :=
    (Complex.ofRealCLM.analyticAt _).comp Real.analyticAt_sin
  have c : AnalyticAt ℝ (fun x : ℝ => (Real.cos x:ℂ)) z :=
    (Complex.ofRealCLM.analyticAt _).comp Real.analyticAt_cos
  have a : AnalyticAt ℝ (A d) z := c.add (analyticAt_const.mul s)
  have b : AnalyticAt ℝ (B d) z := (analyticAt_const.mul c).sub s
  exact ((e.pow 2).mul a).div (a.sub (e.mul b)) h

theorem riccati (h : u d z ≠ 0) : SolvesAt (y d) z := by
  refine ⟨(dy d z h).differentiableAt, ?_⟩
  rw [(dy d z h).deriv, y]
  field_simp
  rw [u]
  ring

theorem cubic_eq (hz : z ≠ 0) (h : u d z ≠ 0) : cubic (y d) z = B d z / u d z := by
  have hn : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  rw [cubic, y]
  field_simp
  rw [u]
  ring

theorem cubic_limit : Tendsto (cubic (y d)) (𝓝[≠] (0:ℝ)) (𝓝 d) := by
  have hu : u d 0 ≠ 0 := by rw [u_zero]; exact one_ne_zero
  have t := (dB d 0).continuousAt.div (du d 0).continuousAt hu
  have e : B d 0 / u d 0 = d := by simp [B]
  conv_rhs => rw [← e]
  refine (t.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((du d 0).continuousAt.eventually_ne hu)] with x hx hx'
  exact (cubic_eq d x hx hx').symm

#print axioms du
#print axioms dy
#print axioms analytic_y
#print axioms riccati
#print axioms cubic_limit
end ADM.Quantum.HJ.Riccati
