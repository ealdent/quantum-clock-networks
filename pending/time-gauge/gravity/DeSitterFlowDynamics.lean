import DeSitterFlowFrame

/-! # Exact Hamilton equations of the tensor oscillator

The time variable is the volume reading on the homogeneous branch.
The ADM input below is the genuine quadratic coefficient for the
polarized axis data of HJCoMoving. The oscillator allows any real k > 0. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

def energy (c k t x p : ℝ) :=
  (size c t ^ 3)⁻¹ * p^2 + size c t * k^2 * x^2 / 4

theorem axis_input (Λ c t : ℝ) (k : ℕ) (b d : ℝ) (hk : 0 < k)
    (hu : b^2+d^2=1) (h : 3*c^2/8 = 2*Λ) (x p : ℝ) :
    Tendsto (fun r : ℝ =>
      movingADM Λ c (region.move (slice c t)
        (x • stretch (logScale c t) (polarizedMode k b d)) r)
        (r • p • tensorDual (logScale c t) k b d) / r^2)
      (𝓝[≠] 0) (𝓝 (energy c k t x p)) :=
  actual_symbol Λ c t k b d hk hu h x p

theorem energy_p (c k t x p : ℝ) :
    HasDerivAt (energy c k t x) (2*p / size c t^3) p := by
  convert (((hasDerivAt_id' p).pow 2).const_mul ((size c t^3)⁻¹)).add_const
    (size c t * k^2 * x^2 / 4) using 1
  norm_num
  ring

theorem energy_x (c k t x p : ℝ) :
    HasDerivAt (fun z => energy c k t z p) (size c t*k^2*x/2) x := by
  convert ((((hasDerivAt_id' x).pow 2).const_mul (size c t*k^2)).div_const 4).const_add
    ((size c t^3)⁻¹ * p^2) using 1
  norm_num
  ring

structure Mode (c k : ℝ) where
  x : ℝ → ℝ
  p : ℝ → ℝ
  dx : ∀ t, HasDerivAt x (2*p t / size c t^3) t
  dp : ∀ t, HasDerivAt p (-(size c t*k^2*x t/2)) t

variable {c k : ℝ}

namespace Mode

def y (f : Mode c k) (t : ℝ) := size c t * f.x t

def momentum (f : Mode c k) (d t : ℝ) :=
  f.p t / size c t + d*hubble c*size c t*f.y t/2

theorem canonical (f g : Mode c k) (d t : ℝ) :
    f.y t * g.momentum d t - f.momentum d t * g.y t =
      f.x t * g.p t - f.p t * g.x t := by
  have ha := size_pos c t
  unfold momentum y
  field_simp
  ring

theorem wronskian (f g : Mode c k) (s t : ℝ) :
    f.x t * g.p t - f.p t * g.x t = f.x s * g.p s - f.p s * g.x s := by
  have h (w : ℝ) : HasDerivAt (fun r => f.x r*g.p r - f.p r*g.x r) 0 w := by
    convert ((f.dx w).mul (g.dp w)).sub ((f.dp w).mul (g.dx w)) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun w => (h w).differentiableAt)
    (fun w => (h w).deriv) t s

/-- Equivalently dy/dη = 2r, since dη/dt = 1/a. -/
theorem y_deriv (f : Mode c k) (t : ℝ) :
    HasDerivAt f.y (2 * f.momentum 1 t / size c t) t := by
  convert (size_deriv c t).mul (f.dx t) using 1
  have ha := size_pos c t
  unfold momentum y
  field_simp
  ring

theorem momentum_deriv (f : Mode c k) (t : ℝ) :
    HasDerivAt (f.momentum 1)
      (-((k^2-2*hubble c^2*size c t^2)*f.y t)/(2*size c t)) t := by
  have ha := size_pos c t
  convert ((f.dp t).div (size_deriv c t) ha.ne').add
    ((((size_deriv c t).const_mul (1*hubble c)).mul (f.y_deriv t)).div_const 2) using 1
  unfold momentum y
  field_simp
  ring

end Mode

/-- Oscillator coordinates with phase kη(t). -/
def cosine (c k A B t : ℝ) := (rot (k*eta c t)).top A B
def sine (c k A B t : ℝ) := (rot (k*eta c t)).bot A B

theorem cosine_deriv (c k A B t : ℝ) :
    HasDerivAt (cosine c k A B) (k/size c t * sine c k A B t) t := by
  have h := (eta_deriv c t).const_mul k
  convert (h.cos.mul_const A).add (h.sin.mul_const B) using 1
  simp only [sine,rot,Step.bot]
  ring

theorem sine_deriv (c k A B t : ℝ) :
    HasDerivAt (sine c k A B) (-(k/size c t) * cosine c k A B t) t := by
  have h := (eta_deriv c t).const_mul k
  convert (h.sin.neg.mul_const A).add (h.cos.mul_const B) using 1
  simp only [cosine,rot,Step.top]
  ring

def solution (c k : ℝ) (hk : 0 < k) (A B : ℝ) : Mode c k where
  x t := (cosine c k A B t - u c k t * sine c k A B t) / size c t
  p t := k/2 * (size c t * sine c k A B t)
  dx t := by
    have ha := size_pos c t
    convert ((cosine_deriv c k A B t).sub
      ((u_deriv c k t).mul (sine_deriv c k A B t))).div (size_deriv c t) ha.ne' using 1
    simp only [Pi.sub_apply,Pi.mul_apply,u]
    field_simp
    ring
  dp t := by
    have ha := size_pos c t
    convert ((size_deriv c t).mul (sine_deriv c k A B t)).const_mul (k/2) using 1
    unfold u
    field_simp
    ring

#print axioms axis_input
#print axioms energy_p
#print axioms energy_x
#print axioms Mode.canonical
#print axioms Mode.wronskian
#print axioms Mode.y_deriv
#print axioms Mode.momentum_deriv
#print axioms solution

end ADM.Quantum.HJ.Flow.DeSitter
