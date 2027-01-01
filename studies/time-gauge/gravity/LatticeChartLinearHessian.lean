import LatticeChartLinearRay

/-! # Polarization of the Fréchet Hessian on all active TT modes -/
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


def crossEnergy (r : ℝ) (x p y q : Coord S) : ℝ :=
  ∑ i : ↥S, ∑ b : Fin 2, (2 * (Real.exp r ^ 3)⁻¹ * p i b * q i b +
    Real.exp r * freqSq i.val.1.val / 2 * x i b * y i b)

theorem potential_sum (x : Coord S) :
    potential S (extend x) =
      ∑ i : ↥S, freqSq i.val.1.val * ((x i 0)^2 + (x i 1)^2) / 4 := by
  rw [potential,← Finset.sum_attach]
  simp only [extend_at x _ (Subtype.property _),Finset.attach_eq_univ]

theorem energy_polarize (r : ℝ) (x p y q : Coord S) :
    quadratic r (field (x+y)) (field (p+q)) =
      quadratic r (field x) (field p) + quadratic r (field y) (field q) +
        crossEnergy r x p y q := by
  rw [field,field,field,field,field,field]
  simp only [quadratic_eq,coordinate_sum,potential_sum,crossEnergy,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp only [Pi.add_apply]
  ring

theorem Chart.hessian (h : Inside s u.t ((r,0,0) : Input S)) (x p y q : Coord S) :
    fderiv ℝ (fderiv ℝ u.H) (r,0,0) (0,x,p) (0,y,q) =
      ∑ i : ↥S, ∑ b : Fin 2, (2 * (Real.exp r ^ 3)⁻¹ * p i b * q i b +
        Real.exp r * freqSq i.val.1.val / 2 * x i b * y i b) := by
  change _ = crossEnergy r x p y q
  have hs : fderiv ℝ (fderiv ℝ u.H) (r,0,0) (0,y,q) (0,x,p) =
      fderiv ℝ (fderiv ℝ u.H) (r,0,0) (0,x,p) (0,y,q) :=
    (u.smooth_H h).isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) (0,y,q) (0,x,p)
  have he : ((0,x+y,p+q) : Input S) = (0,x,p) + (0,y,q) := by
    simp [Prod.mk_add_mk]
  have hsum := u.hessian_ray h (x+y) (p+q)
  simp only [he,map_add,ContinuousLinearMap.add_apply] at hsum
  rw [hs,
    u.hessian_ray h x p,u.hessian_ray h y q,energy_polarize] at hsum
  linarith only [hsum]

#print axioms Chart.hessian
end ADM.Quantum.LatticeChart
