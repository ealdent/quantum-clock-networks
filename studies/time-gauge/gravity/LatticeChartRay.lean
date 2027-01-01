import LatticeChartSecond
import LatticeReducedHamiltonian

/-! # Fixed-scale rays in the single analytic chart -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)


def ray (r : ℝ) (x p : Coord S) (t : ℝ) : Input S := (r,t • x,t • p)

@[simp] theorem ray_zero (r : ℝ) (x p : Coord S) :
    ray r x p 0 = (r,0,0) := by simp [ray]

theorem ray_smooth (r : ℝ) (x p : Coord S) : ContDiff ℝ ∞ (ray r x p) :=
  contDiff_const.prodMk ((contDiff_id.smul contDiff_const).prodMk (contDiff_id.smul contDiff_const))

variable {t : ℝ}

theorem Inside.ray {s t : ℝ} (h : Inside s t ((r,0,0) : Input S)) (x p : Coord S) :
    ∀ᶠ d in 𝓝 (0:ℝ), Inside s t (LatticeChart.ray r x p d) := by
  apply ((ray_smooth r x p).continuous.tendsto 0).eventually
  rw [ray_zero]
  exact h.nhds

theorem Chart.ray_regular (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) (i j : I) :
    SmoothNear (fun t => u.P (ray r x p t) i j) := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp (h.ray x p)
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hr := he (show dist y.1 (0:ℝ) < δ by simpa [Real.dist_eq] using hy)
  have hm : ContDiff ℝ ∞ (fun z : ℝ × Point => (ray r x p z.1,z.2)) :=
    ((ray_smooth r x p).comp contDiff_fst).prodMk contDiff_snd
  exact (((u.analytic_P hr y.2 i j).contDiffAt).comp y hm.contDiffAt).contDiffWithinAt

theorem Chart.ray_core (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), u.core (ray r x p t) = path (field x) t := by
  filter_upwards [h.ray x p,path_q (field_trig x).sym] with t ht hq
  apply Subtype.ext
  rw [← data_eq (u.core _),← data_eq (path _ _),u.metric ht,u.phi,hq,
    LatticeExact.path_scalar_zero (field_trig x).sym]
  simp only [ray,field_scale]

theorem Chart.ray_P (r : ℝ) (x p : Coord S) (t : ℝ) :
    u.P (ray r x p t) = t • dual r (field p) + u.Z (ray r x p t) := by
  simp only [Chart.P,ray,field_scale,dual]
  rw [smul_comm]

theorem ray_charge (r : ℝ) (x p : Coord S) (t : ℝ) (j : I) :
    moment (ray r x p t) j = t^2 * moment (r,x,p) j := by
  simp only [moment,ray,extend_scale,charge,LatticeCharge.angular,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Chart.ray_flux (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) (j : I) :
    ∀ᶠ t in 𝓝 (0:ℝ), LatticeLift.flux (g (path (field x) t)).q (u.P (ray r x p t)) j =
      (t^2 * (Real.exp (-(2*r))*moment (r,x,p) j)) • (1:R) := by
  filter_upwards [h.ray x p,u.ray_core h x p] with t ht he
  have hf := u.flux ht j
  change LatticeLift.flux (Real.exp (2*r) • (g (u.core _)).q) _ _ = _ at hf
  rw [he,flux_scale_left,ray_charge] at hf
  have eq := congrArg (Real.exp (-(2*r)) • ·) hf
  dsimp only at eq
  rw [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul,smul_smul,
    mul_left_comm] at eq
  exact eq

#print axioms Chart.ray_flux
#print axioms Chart.ray_regular
end ADM.Quantum.LatticeChart
