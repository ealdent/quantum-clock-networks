import LatticeAtlasDecode

/-! # Exact decoded fields and projected ADM equations -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

theorem Free.partial {A : Tensor R} (h : Free A) (k : I) : Free (dT chart k A) := by
  refine ⟨fun i j => congrArg (chart.d k) (h.sym i j),?_,?_⟩
  · have e := congrArg (chart.d k) h.trace
    simpa only [pair_delta,diag,map_sum,map_zero,dT] using e
  · funext j
    have e := congrArg (chart.d k) (congrFun h.div j)
    simpa only [divT,map_sum,Pi.zero_apply,map_zero,dT,chart.commute k] using e

theorem Free.zero_flux {A Z : Tensor R} (h : Free A) (hz : Complement Z) (j : I) :
    avg (flux A Z j) = 0 := by
  rw [flux_mean,pair_comm]
  exact hz.cut _ (h.partial j).sym (h.partial j).trace (h.partial j).div

variable (u : Atlas s c)

/-- Comoving TT input, before multiplication by the scale. -/
def Atlas.X (d : State) := u.t • u.h (param s u.t d)
def Atlas.K (d : State) := u.t • u.k (param s u.t d)
def Atlas.Z (d : State) := u.Y (param s u.t d)
def Atlas.P (d : State) := Real.exp (-(2*d.1)) • u.K d + u.Z d
def Atlas.core (d : State) := rawQ u.h u.t (param s u.t d)
def Atlas.z (d : State) := HJ.rescale (2*d.1) (u.core d)
def Atlas.q (d : State) := (g (u.z d)).q
def Atlas.charge (d : State) (j : I) := avg (flux (u.X d) (u.K d) j)
def Atlas.H (d : State) :=
  c/2 * (avg (pair (u.K d) (u.X d)) + Real.exp (2*d.1) * avg (diag (u.Z d)))

theorem Atlas.near : ∀ᶠ d in 𝓝 ((s,0,0):State), Ball s u.t d := ball_nhds s u.radius

theorem Atlas.freeX (d : State) : Free (u.X d) :=
  (u.hsum.free (beam_budget _ position_le) _).scale _

theorem Atlas.freeK (d : State) : Free (u.K d) :=
  (u.ksum.free (beam_budget _ impulse_le) _).scale _

theorem Atlas.complement (d : State) : Complement (u.Z d) := u.regular.aligned.comp _

theorem Atlas.sym (d : State) : Sym (u.P d) :=
  sym_plus (sym_scale (u.freeK d).sym _) (u.complement d).sym

def Atlas.W (d : State) := initial (u.z d) c (u.P d) (u.sym d)

theorem Atlas.phi (d : State) : Quantum.phi (u.core d) = 0 :=
  LatticeExact.path_scalar_zero (u.hsum.free (beam_budget _ position_le) _).sym u.t

theorem Atlas.metric (d : State) : (g (u.core d)).q = delta + u.X d := u.bounds.metric _

theorem Atlas.physical_metric (d : State) :
    u.q d = Real.exp (2*d.1) • (delta + u.X d) := congrArg (Real.exp (2*d.1) • ·) (u.metric d)

theorem Atlas.scalar (h : Ball s u.t d) :
    scalarEq (u.core d) ((2/c)*Real.exp (-d.1)) (u.P d) = 0 := by
  have e := congrFun (congrArg Prod.fst u.solves) (param s u.t d)
  simpa only [system,Prod.fst_zero,Pi.zero_apply,h.amount,h.momentum,Atlas.core,Atlas.P,
    Atlas.K,Atlas.Z] using e

theorem Atlas.vector (h : Ball s u.t d) (j : I) : vectorEq (u.core d) (u.P d) j = 0 := by
  have e := congrFun (congrFun (congrArg Prod.snd u.solves) j) (param s u.t d)
  change vectorEq (u.core d) (rawP u.k s u.t (param s u.t d)+u.Z d) j = 0 at e
  rw [h.momentum] at e
  exact e

#print axioms Atlas.physical_metric
#print axioms Atlas.scalar
#print axioms Atlas.vector
end ADM.Quantum.LatticeAtlas
