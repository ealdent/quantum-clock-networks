import LatticeAtlasGeometry

/-! # The analytic scale momentum is the reduced Hamiltonian -/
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

open HJ.Flow (hubble)
variable (u : Atlas s c)

def Atlas.scaleMomentum (d : State) := 2 * avg (pair (u.P d) (u.q d))

theorem Atlas.scale_law (d : State) : u.H d = -hubble c * u.scaleMomentum d := by
  have h : avg (pair (u.K d) delta) = 0 := by
    rw [pair_comm,(u.freeK d).trace,map_zero]
  have e : avg (pair (u.Z d) delta) = avg (diag (u.Z d)) := by rw [pair_comm,pair_delta]
  have f : avg (pair (u.Z d) (u.X d)) = 0 := by
    rw [pair_comm]
    exact (u.complement d).cut _ (u.freeX d).sym (u.freeX d).trace (u.freeX d).div
  simp only [Atlas.H,Atlas.scaleMomentum,hubble,u.physical_metric,Atlas.P,add_pair,
    rate_pair,pair_add,pair_rate,map_smul,map_add,f,h,e,smul_eq_mul,Real.exp_neg]
  field_simp
  ring

theorem Atlas.analytic_H (h : Ball s u.t d) : AnalyticAt ℝ u.H d := by
  have hm := ((u.bounds.data.add u.regular.cost).pair u.bounds.q).analytic_mean
  have he : ContDiffAt ℝ ω (fun y : State => Real.exp (2*y.1)) d :=
    (contDiffAt_const.mul contDiffAt_fst).exp
  have hc : ContDiffAt ℝ ω (fun _ : State => -hubble c) d := contDiffAt_const
  have h2 : ContDiffAt ℝ ω (fun _ : State => (2:ℝ)) d := contDiffAt_const
  apply (hc.mul (h2.mul (he.mul (hm.contDiffAt.comp d h.analytic)))).analyticAt.congr
  filter_upwards [h.nhds] with y hy
  rw [u.scale_law,Atlas.scaleMomentum]
  change -hubble c * (2 * (Real.exp (2*y.1) * avg (pair
    (rawP u.k s u.t (param s u.t y) + u.Z y) (g (u.core y)).q))) =
    -hubble c * (2 * avg (pair (u.P y) (Real.exp (2*y.1) • (g (u.core y)).q)))
  rw [pair_rate,map_smul,smul_eq_mul,hy.momentum]
  rfl

#print axioms Atlas.scale_law
#print axioms Atlas.analytic_H
end ADM.Quantum.LatticeAtlas
