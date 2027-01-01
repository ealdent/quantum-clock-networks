import TorusMotionBase

/-! # Coefficients for the exact wave contribution above the homogeneous data -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- The bilinear form includes the inverse volume. -/
def kappa (z : Q) (A B : Tensor R) := (g z).w * kin (g z).q A B

def diffK (z z₀ : Q) (A B : Tensor R) := kappa z A B - kappa z₀ A B

/-- First metric derivative of the kinetic density at fixed momentum. -/
def slopeK (z : Q) (P : Tensor R) :=
  (g z).w • TorusMetric.normal P (g z).q - (half R * kappa z P P) • (g z).b

def restK (z z₀ : Q) (X P : Tensor R) := diffK z z₀ P P - pair (slopeK z₀ P) X

/-- Eliminate the trace of the mean complementary momentum. -/
def denom (u : Atlas s c) (d : TorusAtlas.State) :=
  3 - 2 * alpha c d.1 * avg (kappa (u.core (low d)) (u.P (low d)) delta)

def theta (u : Atlas s c) (d : TorusAtlas.State) := 3 / denom u d

def meanP (u : Atlas s c) (d : TorusAtlas.State) :=
  avg (pair delta (waveP u d)) / 3

theorem low_ball (hd : Ball s t d) : Ball s t (low d) :=
  ⟨⟨hd.radius,hd.scale,by change ‖(0 : LatticeAtlas.Sequence)‖ < t; simpa using hd.radius,
    by change ‖(0 : LatticeAtlas.Sequence)‖ < t; simpa using hd.radius⟩,hd.x,hd.p⟩

theorem low_pure (d : TorusAtlas.State) : TorusAtlas.Homogeneous.Pure (low d) := ⟨rfl,rfl⟩

theorem waveQ_free (d : TorusAtlas.State) : LatticeAtlas.Free (waveQ d) :=
  TorusAtlas.frame_free _

theorem freeP_free (d : TorusAtlas.State) : LatticeAtlas.Free (freeP d) :=
  TorusAtlas.frame_free _

theorem waveP_sym (u : Atlas s c) (d : TorusAtlas.State) : Sym (waveP u d) :=
  fun i j => congrArg₂ (· - ·) (u.sym d i j) (u.sym (low d) i j)

theorem low_metric (hd : Ball s u.t d) :
    (g (u.core (low d))).q = delta + TorusModuli.uniform d.2.1.1 := by
  rw [u.metric,u.X_eq (low_ball hd),TorusAtlas.frame_apply]
  simp [low]

theorem split_metric (hd : Ball s u.t d) :
    (g (u.core d)).q = (g (u.core (low d))).q + waveQ d := by
  rw [low_metric hd,u.metric,u.X_eq hd,waveQ,TorusAtlas.frame_apply,TorusAtlas.frame_apply]
  simp [high,add_assoc]

theorem split_momentum (u : Atlas s c) (d : TorusAtlas.State) :
    u.P d = u.P (low d) + waveP u d := (add_sub_cancel _ _).symm

#print axioms low_ball
#print axioms low_pure
#print axioms waveQ_free
#print axioms freeP_free
#print axioms waveP_sym
#print axioms low_metric
#print axioms split_metric
#print axioms split_momentum
end ADM.Quantum.Motion
