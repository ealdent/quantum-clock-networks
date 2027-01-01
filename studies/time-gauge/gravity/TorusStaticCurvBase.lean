import LatticeReducedCurvature
import TorusLapsePoint

/-! # The curvature coefficient along an affine metric germ

The spatially constant background may be anisotropic. Nothing is required
of the scalar component, even away from the base point of the germ. -/
noncomputable section
namespace ADM.Quantum.TorusStaticCurv
open TorusSpace Filter Finset
open scoped Topology
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
open TorusLapse (Cap)
open LatticeAtlas (Free)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 900000

def gradSq (X : Tensor R) : R := ∑ k, pair (dT chart k X) (dT chart k X)

def energy (X : Tensor R) : ℝ := avg (gradSq X)

theorem energy_eq (X : Tensor R) :
    energy X = ∑ k, ∑ i, ∑ j, avg (chart.d k (X i j) ^ 2) := by
  simp only [energy,gradSq,pair,dT,map_sum,sq]

theorem energy_nonneg (X : Tensor R) : 0 ≤ energy X := by
  rw [energy,gradSq,map_sum]
  exact sum_nonneg fun _ _ => LatticeGauge.normSq _

/-- The sign is that of integrated scalar curvature. The reduced
Hamiltonian contains the negative of this quantity. -/
def coeff (z : Q) (X : Tensor R) : ℝ :=
  let C := raised (g z).b (connectionLinear X)
  avg (EinsteinVertex.contract (g z).dens C C)

def radius : ℝ := 1 / 1000000

def Near (z : Q) : Prop :=
  (∀ x, Cap x ((g z).b - delta) radius) ∧
  (∀ x, Cap x ((g z).dens - delta) radius)

theorem geometry_eq {p q : Q} (h : (g p).q = (g q).q) : g p = g q := by
  change (unpack p.val).1 = (unpack q.val).1 at h
  unfold g
  congr 1

theorem coeff_congr {p q : Q} (h : (g p).q = (g q).q) (X : Tensor R) :
    coeff p X = coeff q X := by rw [coeff,coeff,geometry_eq h]

variable {z : ℝ → Q} {X : Tensor R}

/-- Agreement with a region line is only needed for the metric. -/
theorem line_geometry (hs : Sym X)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, (g (z t)).q = (g (z 0)).q + t • X) :
    ∀ᶠ t : ℝ in 𝓝 0, g (region.move (z 0) (pack (X,0)) t) = g (z t) := by
  filter_upwards [move_line (z 0) (X,0) hs,hq] with t ht h
  apply geometry_eq
  rw [h]
  funext i j
  exact congrFun ht (some (i,j))

theorem inverse_jet (hs : Sym X)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, (g (z t)).q = (g (z 0)).q + t • X) :
    EinsteinKinetic.MatJet (fun t => (g (z t)).b) (-both (g (z 0)).b X) := by
  intro i j
  have h := region.jet (z 0) (metric.b i j) (pack (X,0))
  simp only [read_b,Dust.velocity_b,project_pack (X,0) hs,unpack_pack] at h
  apply h.congr
  filter_upwards [line_geometry hs hq] with t ht
  rw [ht]

theorem volume_jet (hs : Sym X)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, (g (z t)).q = (g (z 0)).q + t • X) :
    JetVariation (fun t => (g (z t)).v) ((g (z 0)).dv (both (g (z 0)).b X)) := by
  have h := region.jet (z 0) metric.v (pack (X,0))
  simp only [read_v,velocity_v,project_pack (X,0) hs,unpack_pack] at h
  apply h.congr
  filter_upwards [line_geometry hs hq] with t ht
  rw [ht]

theorem coeff_continuous (hs : Sym X)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, (g (z t)).q = (g (z 0)).q + t • X) :
    ContinuousAt (fun t => coeff (z t) X) 0 := by
  have hb := inverse_jet hs hq
  have hd := hb.scale (volume_jet hs hq)
  have hc (k i j : I) :
      JetVariation (fun t => raised (g (z t)).b (connectionLinear X) k i j)
        (raised (-both (g (z 0)).b X) (connectionLinear X) k i j) := by
    simp only [raised]
    apply EinsteinVertex.jet_sum
    intro l
    simpa only [mul_zero,add_zero] using
      (hb k l).mul (JetVariation.const (connectionLinear X l i j))
  have e := EinsteinVertex.contract_jet (D := fun t => (g (z t)).dens)
    (G := fun t => raised (g (z t)).b (connectionLinear X))
    (u := raised (-both (g (z 0)).b X) (connectionLinear X)) hd hc
  exact e.base.average.continuousAt

theorem action_eq {p q : Q} {t : ℝ} (hc : gradient (g p).q = 0)
    (hq : (g q).q = (g p).q + t • X) :
    EinsteinVertex.action q = t^2 * coeff q X := by
  have h : (g q).G = (algebraMap ℝ R t) • raised (g q).b (connectionLinear X) := by
    change raised (g q).b (EinsteinVertex.first (half R) (gradient (g q).q)) = _
    rw [hq,EinsteinVertex.gradient_add,EinsteinVertex.gradient_smul,hc,zero_add,
      EinsteinVertex.first_mul,EinsteinVertex.raised_mul₂]
    rfl
  rw [EinsteinVertex.gamma_gamma,h,EinsteinVertex.contract_mul₂,
    EinsteinVertex.contract_mul₃,← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,pow_two,mul_assoc,coeff]

theorem expansion (hs : Sym X) (hc : gradient (g (z 0)).q = 0)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, (g (z t)).q = (g (z 0)).q + t • X) :
    ContinuousAt (fun t => coeff (z t) X) 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, EinsteinVertex.action (z t) = t^2 * coeff (z t) X :=
  ⟨coeff_continuous hs hq,hq.mono fun _ ht => action_eq hc ht⟩

theorem action_limit (hs : Sym X) (hc : gradient (g (z 0)).q = 0)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, (g (z t)).q = (g (z 0)).q + t • X) :
    Tendsto (fun t : ℝ => EinsteinVertex.action (z t) / t^2) (𝓝[≠] 0) (𝓝 (coeff (z 0) X)) := by
  obtain ⟨h,e⟩ := expansion hs hc hq
  refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds e] with t ht he
  change t ≠ 0 at ht
  rw [he,mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]

#print axioms energy_eq
#print axioms coeff_congr
#print axioms inverse_jet
#print axioms volume_jet
#print axioms expansion
#print axioms action_limit
end ADM.Quantum.TorusStaticCurv
