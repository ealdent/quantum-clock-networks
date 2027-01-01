import TorusMovingBendBase
import TorusMovingCurvBase
import TorusSplitMotion
import TorusMotionWindow

/-! # Comparisons on a common clock slice -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

def momentum (u : Atlas s c) (d z : Input) := u.P d - u.P z
def free (d z : Input) := frame (d.2.2 - z.2.2)
def strength (d z : Input) := H2 (displacement d z) + M (free d z)

def gap (u : Atlas s c) (d z : Input) := u.H d - u.H z - fderiv ℝ u.H z (d-z)

theorem momentum_eq (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    momentum u d z = exp (-(2*z.1)) • free d z + (u.Z d - u.Z z) := by
  rw [momentum,u.decoded_momentum hd,u.decoded_momentum hz,hr,free,map_sub,smul_sub]
  abel

theorem complement (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    LatticeChart.Complement (momentum u d z - exp (-(2*z.1)) • free d z) := by
  rw [momentum_eq hd hz hr,add_sub_cancel_left]
  refine ⟨fun i j => congrArg₂ (· - ·) ((u.complement d).sym i j)
    ((u.complement z).sym i j),?_⟩
  intro F hF ht hv
  rw [pair_sub,map_sub,(u.complement d).cut F hF ht hv,
    (u.complement z).cut F hF ht hv,sub_zero]

theorem shift_zero (b : Gauge u) (hd : Ball s u.t d) (z : Input) :
    avg (pair (u.P d) (lie chart (wind b z) (g (u.core d)).q)) = 0 := by
  have e (i : I) : avg (wind b z i) = 0 := by
    rw [wind,Pi.smul_apply,map_smul,b.zero,smul_zero]
  rw [TorusAtlas.Complementary.vector_polar _ _ _ e,
    show LatticeChart.vectorEq (u.core d) (u.P d) = 0 from funext (u.vector hd)]
  simp [dot]

def density (u : Atlas s c) (d : Input) :=
  kappa (u.core d) (u.P d) (u.P d) - rho (u.core d)

theorem read_energy (hd : Ball s u.t d) : u.H d = exp d.1 * avg (density u d) := by
  rw [Osgood.Static.rescaled hd,density,map_sub]
  rfl

#print axioms momentum_eq
#print axioms complement
#print axioms shift_zero
#print axioms read_energy

end ADM.Quantum.Motion.Moving
