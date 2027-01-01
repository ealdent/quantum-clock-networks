import LatticeReducedJets
import EinsteinVertexScale

/-! # Quadratic and cubic spatial curvature on the affine metric pencil -/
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
open EinsteinVertex (action gradient raised jet_sum)

def connectionLinear (h : Tensor R) :=
  EinsteinVertex.first (half R) (gradient h)

def connectionFactor (h : Tensor R) (t : ℝ) :=
  raised (g (path h t)).b (connectionLinear h)

def curvatureFactor (h : Tensor R) (t : ℝ) :=
  avg (EinsteinVertex.contract (g (path h t)).dens (connectionFactor h t) (connectionFactor h t))

/-- The cubic coefficient of positive integrated scalar curvature in
the affine coordinates q = I + t h. -/
def curvatureCubic (h : Tensor R) :=
  let G := connectionLinear h
  let D := raised (-h) G
  avg (EinsteinVertex.contract (-h) G G +
    EinsteinVertex.contract delta D G + EinsteinVertex.contract delta G D)

theorem connection_zero (h : Tensor R) : connectionFactor h 0 = connectionLinear h := by
  rw [connectionFactor,path_start,HJ.origin_inverse,EinsteinVertex.raised_delta]

theorem curvature_zero (h : Tensor R) :
    curvatureFactor h 0 = EinsteinVertex.quadratic h := by
  rw [curvatureFactor,connection_zero,path_start,EinsteinVertex.flat_density]
  rfl

variable {h : Tensor R}

theorem connection_factor {t : ℝ} (ht : (g (path h t)).q = delta + t • h) :
    (g (path h t)).G = (algebraMap ℝ R t) • connectionFactor h t := by
  have d : gradient delta = 0 := funext fun i => dT_delta i
  change raised (g (path h t)).b (EinsteinVertex.first (half R) (gradient (g (path h t)).q)) = _
  rw [ht,EinsteinVertex.gradient_add,EinsteinVertex.gradient_smul,d,zero_add,
    EinsteinVertex.first_mul,EinsteinVertex.raised_mul₂]
  rfl

theorem curvature_factor (hh : Sym h) :
    ∀ᶠ t in 𝓝 (0:ℝ), action (path h t) = t^2 * curvatureFactor h t := by
  filter_upwards [path_q hh] with t ht
  rw [EinsteinVertex.gamma_gamma,connection_factor ht,EinsteinVertex.contract_mul₂,
    EinsteinVertex.contract_mul₃,← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,pow_two,mul_assoc,curvatureFactor]

theorem connection_jet (hh : Sym h) (i j k : I) :
    JetVariation (fun t => connectionFactor h t i j k) (raised (-h) (connectionLinear h) i j k) := by
  simp only [connectionFactor,raised]
  apply jet_sum
  intro l
  simpa only [mul_zero,add_zero] using (b_jet hh i l).mul
    (JetVariation.const (connectionLinear h l j k))

theorem curvature_derivative (hh : Transverse h) :
    HasDerivAt (curvatureFactor h) (curvatureCubic h) 0 := by
  have e := EinsteinVertex.contract_jet (D := fun t => (g (path h t)).dens)
    (G := connectionFactor h) (d := -h) (u := raised (-h) (connectionLinear h))
    (dens_jet hh) (connection_jet hh.sym)
  simp only [path_start,EinsteinVertex.flat_density,connection_zero] at e
  exact e.base.average

theorem curvature_continuous (hh : Sym h) : ContinuousAt (curvatureFactor h) 0 := by
  have hv := region.jet (flat 0) metric.v (pack (h,0))
  simp only [read_v] at hv
  have hd := (b_jet hh).scale hv
  have e := EinsteinVertex.contract_jet (D := fun t => (g (path h t)).dens)
    (G := connectionFactor h) (u := raised (-h) (connectionLinear h))
    hd (connection_jet hh)
  exact e.base.average.continuousAt

theorem curvature_quadratic (hh : Sym h) :
    EinsteinVertex.quadratic h =
      -(pairing (HJ.hessianAt HJ.background (HJ.curvature 1) (packT h)) (packT h) / 2) := by
  have e := (curvature_continuous hh).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [curvature_zero] at e
  have d := (HJ.curvature_limit HJ.curvature_stationary (packT h)).neg
  refine tendsto_nhds_unique e (d.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (curvature_factor hh)]
    with t ht ha
  change t ≠ 0 at ht
  simp only [show region.move HJ.background (packT h) t = path h t from rfl]
  rw [EinsteinVertex.curvature_sign _ (path_scalar_zero hh t), ha]
  field_simp

#print axioms curvature_derivative
#print axioms curvature_quadratic
end ADM.Quantum.LatticeReduced
