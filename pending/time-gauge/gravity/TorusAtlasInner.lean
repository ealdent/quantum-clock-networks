import TorusAtlasSolve

/-! # The decoded fields on the internal chart -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

variable (u : Atlas s c)

def Atlas.xw (d : State) := u.t • u.h (param s u.t d)
def Atlas.kw (d : State) := u.t • u.k (param s u.t d)
def Atlas.zw (d : State) := u.Y (param s u.t d)
def Atlas.pw (d : State) := Real.exp (-(2*d.1)) • u.kw d + u.zw d
def Atlas.cw (d : State) := rawQ u.h u.t (param s u.t d)
def Atlas.gw (d : State) := HJ.rescale (2*d.1) (u.cw d)
def Atlas.qw (d : State) := (g (u.gw d)).q
def Atlas.πw (d : State) := c • (volumeCovector (u.gw d) 1).1 + u.pw d
def Atlas.hw (d : State) := -HJ.Flow.hubble c * (2 * avg (pair (u.pw d) (u.qw d)))

theorem Atlas.scalar_inner (h : Ball s u.t d) :
    scalarEq (u.cw d) ((2/c)*Real.exp (-d.1)) (u.pw d) = 0 := by
  have e := congrFun (congrArg Prod.fst u.solves) (param s u.t d)
  simpa only [system,Prod.fst_zero,Pi.zero_apply,h.amount,h.momentum,Atlas.cw,Atlas.pw,
    Atlas.kw,Atlas.zw] using e

theorem Atlas.vector_inner (h : Ball s u.t d) (j : I) : vectorEq (u.cw d) (u.pw d) j = 0 := by
  have e := congrFun (congrFun (congrArg Prod.snd u.solves) j) (param s u.t d)
  change vectorEq (u.cw d) (rawP u.k s u.t (param s u.t d)+u.zw d) j = 0 at e
  rw [h.momentum] at e
  exact e

#print axioms Atlas.scalar_inner
#print axioms Atlas.vector_inner
end ADM.Quantum.TorusAtlas
