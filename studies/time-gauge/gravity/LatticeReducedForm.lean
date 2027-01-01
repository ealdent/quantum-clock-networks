import LatticeReducedSolution
import HJOrbit

/-! # The spatial ADM one-form on comoving TT and scale directions -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)
open HJ (rescale)
open HJ.Flow (hubble)
open LatticeCharge (idx)

def dVol (z : Q) (U : Tensor R) : ℝ :=
  deriv (fun r => HJ.volume.val (region.move z (packT U) r)) 0

theorem dVol_eq (z : Q) (U : Tensor R) :
    dVol z U = avg (pair (volumeCovector z 1).1 U) := by
  have e := (HJ.momentumAt_deriv z HJ.volume (packT U)).deriv
  rw [volume_unpacked] at e
  exact e.trans (field_pair (volumeCovector z 1).1 U)

def coordinates (S : Finset Site) (p y : Data) : ℝ :=
  ∑ i ∈ S, (p (idx i 0) * y (idx i 0) + p (idx i 1) * y (idx i 1))

theorem coordinate_pair (S : Finset Site) (p y : Data) :
    avg (pair (metricField S p) (metricField S y)) = coordinates S p y := by
  rw [← field_pair,metric_pack,metric_pack,coordinates]
  conv_lhs => arg 2; rw [synth]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LatticeCharge.sectionField,map_add,map_smul,map_smul,LatticeCharge.probe S p hi,
    LatticeCharge.probe S p hi,smul_eq_mul,smul_eq_mul]
  ring

variable {S : Finset Site} {x p : Data} {c s : ℝ} (u : Solution s c S x p)

/-- U varies the comoving metric. The parameter λ is the variation of log a. -/
def Solution.tangent (t ℓ : ℝ) (U : Tensor R) :=
  Real.exp (2*s) • U + (2*ℓ) • u.q t

def Solution.curve (_u : Solution s c S x p) (t ℓ : ℝ) (U : Tensor R) (v : ℝ) : Q :=
  rescale (2*(s+ℓ*v)) (region.move (path (metricField S x) t) (packT U) v)

theorem Solution.tangent_at (t ℓ : ℝ) {U : Tensor R} (hu : Sym U) (i j : I) (y : Point) :
    HasDerivAt (fun v => eval y ((g (u.curve t ℓ U v)).q i j))
      (eval y (u.tangent t ℓ U i j)) 0 := by
  let z := path (metricField S x) t
  have e : HasDerivAt (fun v => Real.exp (2*(s+ℓ*v)) *
      (eval y ((g z).q i j) + v * eval y (U i j)))
      (eval y (u.tangent t ℓ U i j)) 0 := by
    have a := ((((hasDerivAt_id' (0:ℝ)).const_mul ℓ).const_add s).const_mul 2).exp
    have b := ((hasDerivAt_id' (0:ℝ)).mul_const (eval y (U i j))).const_add (eval y ((g z).q i j))
    convert a.mul b using 1
    change eval y ((Real.exp (2*s) • U i j) +
      (2*ℓ) • Real.exp (2*s) • (g z).q i j) = _
    simp only [map_add,map_smul,smul_eq_mul,mul_zero,zero_mul,add_zero]
    ring
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [move_line z (U,0) hu] with v hv
  change eval y (Real.exp (2*(s+ℓ*v)) • (region.move z (pack (U,0)) v).val (some (i,j))) = _
  rw [hv,Pi.add_apply,Pi.smul_apply,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

def Solution.oneForm (t ℓ : ℝ) (U : Tensor R) :=
  avg (pair (u.W t).P (u.tangent t ℓ U))

/-- Momentum conjugate to log a, after subtracting the exact volume term. -/
def Solution.scaleMomentum (t : ℝ) := 2 * avg (pair (u.P t) (u.q t))

/-- The negative scale momentum in the background de Sitter parameter,
where d log a / dτ = -c/4. -/
def Solution.H (t : ℝ) := -hubble c * u.scaleMomentum t

theorem Solution.pullback (t ℓ : ℝ) (T : Finset Site) (y : Data) :
    u.oneForm t ℓ (metricField T y) =
      c * dVol (pencil s (metricField S x) t) (u.tangent t ℓ (metricField T y)) +
      t * avg (pair (metricField S p) (metricField T y)) + ℓ * u.scaleMomentum t := by
  have hU : avg (pair (u.P t) (metricField T y)) =
      t * Real.exp (-(2*s)) * avg (pair (metricField S p) (metricField T y)) := by
    simp only [Solution.P,lifted,dual,add_pair,rate_pair,map_add,map_smul,
      (u.regular.normal _).metric,smul_eq_mul,mul_zero,add_zero,mul_assoc]
  have hP : (u.W t).P = c • (volumeCovector (pencil s (metricField S x) t) 1).1 + u.P t :=
    u.momentum t
  rw [Solution.oneForm,hP,add_pair,rate_pair,map_add,map_smul,smul_eq_mul,dVol_eq]
  rw [add_assoc]
  congr 1
  rw [Solution.tangent,pair_add,pair_rate,pair_rate,map_add,map_smul,map_smul,hU,
    smul_eq_mul,smul_eq_mul,Real.exp_neg,Solution.scaleMomentum]
  field_simp

theorem Solution.canonical (t τ : ℝ) (y : Data) :
    u.oneForm t (hubble c * τ) (metricField S y) =
      c * dVol (pencil s (metricField S x) t)
        (u.tangent t (hubble c * τ) (metricField S y)) +
      t * coordinates S p y - τ * u.H t := by
  rw [u.pullback,coordinate_pair,Solution.H]
  ring

theorem Solution.mean_correction (t : ℝ)
    (hq : u.q t = Real.exp (2*s) • (delta + t • metricField S x)) :
    u.H t = c/2 * t^2 * (coordinates S p x +
      Real.exp (2*s) * avg (diag (u.Z (Real.arcsin (t/u.δ))))) := by
  let k := metricField S p
  have e : avg (pair k delta) = 0 := by rw [pair_comm,(metric_tt S p).trace,map_zero]
  have f (A : Tensor R) : avg (pair A delta) = avg (diag A) := by rw [pair_comm,pair_delta]
  simp only [Solution.H,Solution.scaleMomentum,hubble,hq,Solution.P,lifted,dual,add_pair,
    rate_pair,pair_add,pair_rate,map_smul,map_add,(u.regular.normal _).metric,
    coordinate_pair,show avg (pair (metricField S p) delta) = 0 from e,
    f (u.Z _),smul_eq_mul,Real.exp_neg]
  field_simp
  ring

#print axioms Solution.pullback
#print axioms Solution.canonical
#print axioms Solution.mean_correction
end ADM.Quantum.LatticeReduced
