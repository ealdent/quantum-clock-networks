import LatticeChartDecode

/-! # The chosen common family of nonlinear data -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff

def boxZ (S : Finset Site) (t : ℝ) := base (perturb S) t
def boxD (S : Finset Site) (s c t : ℝ) := amount (Real.exp (-s)) c (lengthAngle S) t
def boxP (S : Finset Site) (s t : ℝ) := prepare (Real.exp (-s)) (lengthAngle S) (tangentData S) t

/-- One common collection of Fourier records, chosen before evaluating
the scale, active comoving coordinates or momenta. -/
structure Chart (S : Finset Site) (s c : ℝ) where
  t : ℝ
  M : ℝ
  D : ℝ
  Y : Mat (Input S)
  branch : c ≠ 0
  radius : 0 < t
  bounds : Window (boxZ S t) (boxD S s c t) (boxP S s t) (t • perturb S) M D
  regular : Regular (linked (boxZ S t) (boxD S s c t) (boxP S s t)) Y (2*M)
  solves : system (boxZ S t) (boxD S s c t) (boxP S s t) Y = 0

theorem chart_exists (S : Finset Site) (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Nonempty (Chart S s c) := by
  obtain ⟨t,M,D,Y,ht,hw,hr,he⟩ :=
    joint_box (angular_shape (xAngle S)) (angular_shape (pAngle S))
      (Real.exp (-s)) c (lengthAngle S)
  exact ⟨⟨t,M,D,Y,hc,ht,hw,hr,he⟩⟩

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c)

def Chart.core (d : Input S) := boxZ S u.t (bind s u.t d)
def Chart.Z (d : Input S) := u.Y (bind s u.t d)
def Chart.H (d : Input S) := ham c d (u.Z d)
def Chart.P (d : Input S) := Real.exp (-(2*d.1)) • field d.2.2 + u.Z d

def Chart.z (d : Input S) := HJ.rescale (2*d.1) (u.core d)

def Chart.q (d : Input S) := (g (u.z d)).q

theorem Chart.near :
    ∀ᶠ d : Input S in 𝓝 (s,0,0), Inside s u.t d := inside_nhds s S u.radius

theorem Chart.complement (d : Input S) : Complement (u.Z d) := u.regular.aligned.comp _

theorem Chart.sym (d : Input S) : Sym (u.P d) :=
  sym_plus (sym_scale (field_trig d.2.2).sym _) (u.complement d).sym

def Chart.W (d : Input S) := initial (u.z d) c (u.P d) (u.sym d)

theorem Chart.phi (d : Input S) : Quantum.phi (u.core d) = 0 :=
  LatticeExact.path_scalar_zero (field_trig (signal (bind s u.t d).2.1)).sym u.t

variable {d : Input S}

theorem Chart.metric (h : Inside s u.t d) :
    (g (u.core d)).q = delta + field d.2.1 := by
  rw [Chart.core,u.bounds.metric,Pi.smul_apply,h.perturb]

theorem Chart.physical_metric (h : Inside s u.t d) :
    u.q d = Real.exp (2*d.1) • (delta + field d.2.1) :=
  congrArg (Real.exp (2*d.1) • ·) (u.metric h)

theorem Chart.scalar (h : Inside s u.t d) :
    scalarEq (u.core d) ((2/c)*Real.exp (-d.1)) (u.P d) = 0 := by
  have e := congrFun (congrArg Prod.fst u.solves) (bind s u.t d)
  simpa only [system,Prod.fst_zero,Pi.zero_apply,boxD,h.amount,boxP,h.prepare] using e

theorem Chart.vector (h : Inside s u.t d) (j : I) :
    vectorEq (u.core d) (u.P d) j = 0 := by
  have e := congrFun (congrFun (congrArg Prod.snd u.solves) j) (bind s u.t d)
  change vectorEq (u.core d) (boxP S s u.t (bind s u.t d) + u.Z d) j = 0 at e
  rwa [boxP,h.prepare] at e

#print axioms chart_exists
#print axioms Chart.physical_metric
#print axioms Chart.scalar
#print axioms Chart.vector
end ADM.Quantum.LatticeChart
