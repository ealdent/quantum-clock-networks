import TorusAtlasInner

/-! # Physical fields and Hamiltonian on the common weighted ball -/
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

def Atlas.X (d : State) := u.xw (weaken d)
def Atlas.K (d : State) := u.kw (weaken d)
def Atlas.Z (d : State) := u.zw (weaken d)
def Atlas.P (d : State) := Real.exp (-(2*d.1)) • u.K d + u.Z d
def Atlas.core (d : State) := u.cw (weaken d)
def Atlas.z (d : State) := HJ.rescale (2*d.1) (u.core d)
def Atlas.q (d : State) := (g (u.z d)).q
def Atlas.charge (d : State) (j : I) := avg (flux (u.X d) (u.K d) j)
def Atlas.H (d : State) := u.hw (weaken d)
def Atlas.scaleMomentum (d : State) := 2 * avg (pair (u.P d) (u.q d))

theorem Atlas.scale_law (d : State) : u.H d = -HJ.Flow.hubble c * u.scaleMomentum d := rfl

theorem Atlas.near : ∀ᶠ d in 𝓝 ((s,0,0):State), Ball s u.t d := ball_nhds s u.radius

theorem Atlas.freeX (d : State) : Free (u.X d) :=
  (u.hsum.free xIn_le _).scale _

theorem Atlas.freeK (d : State) : Free (u.K d) :=
  (u.ksum.free pIn_le _).scale _

theorem Atlas.complement (d : State) : Complement (u.Z d) := u.regular.aligned.comp _

theorem Atlas.sym (d : State) : Sym (u.P d) :=
  sym_plus (sym_scale (u.freeK d).sym _) (u.complement d).sym

def Atlas.W (d : State) := initial (u.z d) c (u.P d) (u.sym d)

theorem Atlas.phi (d : State) : Quantum.phi (u.core d) = 0 :=
  LatticeExact.path_scalar_zero (u.hsum.free xIn_le _).sym u.t

theorem Atlas.metric (d : State) : (g (u.core d)).q = delta + u.X d := u.bounds.metric _

theorem Atlas.physical_metric (d : State) :
    u.q d = Real.exp (2*d.1) • (delta + u.X d) := congrArg (Real.exp (2*d.1) • ·) (u.metric d)

theorem Atlas.scalar (h : Ball s u.t d) :
    scalarEq (u.core d) ((2/c)*Real.exp (-d.1)) (u.P d) = 0 := u.scalar_inner h.relaxed

theorem Atlas.vector (h : Ball s u.t d) (j : I) : vectorEq (u.core d) (u.P d) j = 0 :=
  u.vector_inner h.relaxed j

#print axioms Atlas.scale_law
#print axioms Atlas.physical_metric
#print axioms Atlas.scalar
#print axioms Atlas.vector
end ADM.Quantum.TorusAtlas
