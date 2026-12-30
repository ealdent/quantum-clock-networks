import LatticeAtlasSpread
import LatticeAtlasHamiltonian

/-! # One solution and two resolutions
After weakening the coefficient norm, the two systems have identical fields
at the chosen input. Pointwise uniqueness equates their corrections. -/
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

variable (v : Soft s c) (u : Atlas s c)

def Soft.tag (d : State) := param s v.t (soften d)

theorem Soft.tag_limit (e : u.t ≤ v.t) (h : Ball s u.t d) :
    Tendsto (fun S => v.tag (cutoff S d)) atTop (𝓝 (v.tag d)) :=
  (h.soften e).analytic.continuousAt.tendsto.comp (cutoff_limit d)

theorem Soft.core (e : u.t ≤ v.t) (h : Ball s u.t d) :
    rawQ v.h v.t (v.tag d) = u.core d := by
  have eq : v.t • v.h (v.tag d) = u.X d :=
    spread_eq v.hsum _ (h.soften e).position (u.expansionX h)
  have ep : Quantum.phi (rawQ v.h v.t (v.tag d)) = 0 :=
    LatticeExact.path_scalar_zero (v.hsum.free (spread_budget _ position_le) _).sym v.t
  apply Subtype.ext
  rw [← data_eq (rawQ _ _ _),← data_eq (u.core d),ep,u.phi,v.bounds.metric,
    Pi.smul_apply,eq,u.metric]

def Soft.raw (w : State) := rawP v.k s v.t w + v.Y w

theorem Soft.background (e : u.t ≤ v.t) (h : Ball s u.t d) :
    rawP v.k s v.t (v.tag d) = Real.exp (-(2*d.1)) • u.K d := by
  have eq : v.t • v.k (v.tag d) = u.K d :=
    spread_eq v.ksum _ (h.soften e).impulse (u.expansionK h)
  rw [Soft.tag,(h.soften e).momentum]
  exact congrArg (Real.exp (-(2*d.1)) • ·) eq

theorem Soft.correction (e : u.t ≤ v.t) (h : Ball s u.t d) :
    v.Y (v.tag d) = u.Z d := by
  refine v.bounds.compare u.bounds v.regular u.regular v.solves u.solves
    (s := v.tag d) (t := param s u.t d) (v.core u e h) ?_ ?_
  · rw [Soft.tag,(h.soften e).amount,h.amount]
    rfl
  · rw [v.background u e h,h.momentum]
    rfl

theorem Soft.raw_eq (e : u.t ≤ v.t) (h : Ball s u.t d) : v.raw (v.tag d) = u.P d := by
  rw [Soft.raw,v.background u e h,v.correction u e h,Atlas.P]

def Soft.metric (r : ℝ) (w : State) := Real.exp (2*r) • (g (rawQ v.h v.t w)).q
def Soft.momentum (r : ℝ) (w : State) :=
  c • Real.exp r • (volumeCovector (rawQ v.h v.t w) 1).1 + v.raw w

def Soft.energy (r : ℝ) (w : State) :=
  -HJ.Flow.hubble c * (2 * avg (pair (v.raw w) (v.metric r w)))

theorem Soft.metric_eq (e : u.t ≤ v.t) (h : Ball s u.t d) :
    v.metric d.1 (v.tag d) = u.q d := by
  rw [Soft.metric,v.core u e h]
  rfl

theorem Soft.momentum_eq (e : u.t ≤ v.t) (h : Ball s u.t d) :
    v.momentum d.1 (v.tag d) = (u.W d).P := by
  rw [Soft.momentum,v.core u e h,v.raw_eq u e h]
  change _ = c • (volumeCovector (HJ.rescale (2*d.1) (u.core d)) 1).1 + u.P d
  rw [scale_volume_gradient]

theorem Soft.energy_eq (e : u.t ≤ v.t) (h : Ball s u.t d) :
    v.energy d.1 (v.tag d) = u.H d := by
  rw [Soft.energy,v.metric_eq u e h,v.raw_eq u e h,u.scale_law,Atlas.scaleMomentum]

#print axioms Soft.correction
#print axioms Soft.momentum_eq
#print axioms Soft.energy_eq
end ADM.Quantum.LatticeAtlas
