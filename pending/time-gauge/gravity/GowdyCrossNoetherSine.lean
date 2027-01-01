import GowdyCrossNoetherTurn
import GowdyCrossDual
import GowdyCrossMap
import GowdyCrossRank

/-! # Global periodic vacuum solutions with a sine profile at rest

For arbitrary amplitude A and positive initial time s, the nonlinear map
of a polarized development gives φ = 0, ψ = A sin x and both velocities
zero at s. The mixed curvature is nonzero when A is nonzero.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Noether.Sine
open Cauchy Real Canonical
open scoped Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def data (A : ℝ) : Data where
  g _ := 0
  p x := A * cos x
  g2 := contDiff_const
  p1 := contDiff_const.mul Real.contDiff_cos

def seed (A s : ℝ) := (data A).solution s
def φ (A s : ℝ) := bend (seed A s)
def ψ (A s : ℝ) := dual (seed A s) s 0
def γ (A s c : ℝ) := (data A).gamma s c

variable (A : ℝ) {s L : ℝ}

theorem circle_data : (data A).Circle := by
  exact ⟨fun _ => rfl,fun x => by simp only [data,cos_add_two_pi]⟩

theorem momentum_zero : (data A).momentum = 0 := by
  simp [Data.momentum,data]

theorem development (hs : 0 < s) (c : ℝ) : Development (data A) s c (seed A s) (γ A s c) :=
  Data.develop (circle_data A) (momentum_zero A) hs c

theorem initial (hs : 0 < s) : Trace (data A) s (seed A s) :=
  (data A).solution_initial hs

theorem seed_initial (hs : 0 < s) (x : ℝ) :
    seed A s (s,x) = 0 ∧ s * dt (seed A s) (s,x) = A * cos x ∧ dx (seed A s) (s,x) = 0 := by
  have h := initial A hs
  refine ⟨(h x).1,(h x).2,?_⟩
  rw [h.dx_eq]
  exact (hasDerivAt_const x (0:ℝ)).deriv

theorem duality (hs : 0 < s) : Dual (seed A s) (ψ A s) :=
  dual_dual (development A hs 0).field (development A hs 0).wave hs 0

theorem smooth_φ (hs : 0 < s) : Smooth2 (φ A s) := smooth_bend (development A hs 0).field

theorem smooth_ψ (hs : 0 < s) : Smooth2 (ψ A s) :=
  dual_smooth (development A hs 0).field (development A hs 0).wave hs 0

theorem periodic_φ (hs : 0 < s) : Periodic (φ A s) := periodic_bend (development A hs 0).periodic

theorem sine_primitive (x : ℝ) : (∫ y in 0..x, A*cos y) = A*sin x := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := sin) (fun y _ => hasDerivAt_sin y) (continuous_cos.intervalIntegrable _ _),
    sin_zero,sub_zero]

theorem periodic_ψ (hs : 0 < s) : Periodic (ψ A s) := by
  have h := development A hs 0
  apply (dual_periodic_iff h.field h.wave h.periodic hs 0).mpr
  simp_rw [fun x => (seed_initial A hs x).2.1]
  rw [sine_primitive,sin_two_pi,mul_zero]

theorem equations (hs : 0 < s) (c : ℝ) : Equations (φ A s) (ψ A s) (γ A s c) :=
  equations_bend (development A hs c).field (duality A hs) (development A hs c).reduced

theorem waves (hs : 0 < s) : Waves (φ A s) (ψ A s) :=
  fun p hp => ⟨(equations A hs 0 p hp).1,(equations A hs 0 p hp).2.1⟩

theorem completion (hL : 0 < L) (hs : 0 < s) (c : ℝ) :
    Completion L (φ A s) (ψ A s) (γ A s c) := by
  have h := development A hs c
  exact ⟨h.potential,(toroidal_iff.mp h.torus).2,
    (Scale.vacuum_iff hL (smooth_φ A hs).regular (smooth_ψ A hs).regular
      h.potential.regular).mpr (equations A hs c)⟩

theorem initial_φ (hs : 0 < s) (x : ℝ) :
    φ A s (s,x) = 0 ∧ dt (φ A s) (s,x) = 0 ∧ dx (φ A s) (s,x) = 0 := by
  have h := (development A hs 0).field
  unfold φ
  rw [dt_bend h (p := (s,x)) hs,dx_bend h (p := (s,x)) hs]
  simp [bend,(seed_initial A hs x).1]

theorem initial_ψ (hs : 0 < s) (x : ℝ) :
    ψ A s (s,x) = A * sin x ∧ dt (ψ A s) (s,x) = 0 ∧ dx (ψ A s) (s,x) = A * cos x := by
  have h := duality A hs
  rw [h.t (s,x) hs,h.x (s,x) hs]
  simp only [(seed_initial A hs x).2.2,mul_zero,(seed_initial A hs x).2.1,
    and_true,ψ,dual,intervalIntegral.integral_same,zero_add]
  simp_rw [fun y => (seed_initial A hs y).2.1]
  exact sine_primitive A x

theorem mixed (hA : A ≠ 0) (hs : 0 < s) (c : ℝ) :
    Riem (φ A s) (ψ A s) (γ A s c) 0 1 2 3 (s,0) ≠ 0 := by
  rw [mixed_curvature_ne_iff (smooth_φ A hs).regular (smooth_ψ A hs).regular
    (development A hs c).potential.regular (s,0) hs]
  simp only [jac,(initial_φ A hs 0).2.1,(initial_φ A hs 0).2.2,zero_mul,sub_zero,
    (initial_ψ A hs 0).2.2,cos_zero,mul_one]
  exact Ne.symm (div_ne_zero hA hs.ne')

theorem no_diagonal (hA : A ≠ 0) (hs : 0 < s) :
    ¬ DiagonalOn (φ A s) (ψ A s) (𝓝 (s,0)) :=
  no_local_diagonal_of_mixed (smooth_φ A hs).regular (smooth_ψ A hs).regular
    (development A hs 0).potential.regular (s,0) hs (mixed A hA hs 0)

#print axioms data
#print axioms seed
#print axioms φ
#print axioms ψ
#print axioms γ
#print axioms circle_data
#print axioms momentum_zero
#print axioms development
#print axioms initial
#print axioms seed_initial
#print axioms duality
#print axioms smooth_φ
#print axioms smooth_ψ
#print axioms periodic_φ
#print axioms sine_primitive
#print axioms periodic_ψ
#print axioms equations
#print axioms waves
#print axioms completion
#print axioms initial_φ
#print axioms initial_ψ
#print axioms mixed
#print axioms no_diagonal
end ADM.Gowdy.Cross.Noether.Sine
