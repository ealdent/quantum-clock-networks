import LatticeChartOrbit

/-! # Joint smoothness and a common invariant Hamiltonian germ -/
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
variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

theorem coordinate_sum (x y : Coord S) :
    coordinates S (extend x) (extend y) =
      ∑ i : ↥S, (x i 0 * y i 0 + x i 1 * y i 1) := by
  rw [coordinates,← Finset.sum_attach]
  simp only [extend_at x _ (Subtype.property _),extend_at y _ (Subtype.property _),
    Finset.attach_eq_univ]

theorem coordinate_diff {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun d : Input S => coordinates S (extend d.2.2) (extend d.2.1)) d := by
  simp only [coordinate_sum]
  refine ContDiffAt.sum fun i _ => ?_
  exact ((((channel i 0).comp (pAngle S)).contDiff.contDiffAt).mul
    (((channel i 0).comp (xAngle S)).contDiff.contDiffAt)).add
      ((((channel i 1).comp (pAngle S)).contDiff.contDiffAt).mul
        (((channel i 1).comp (xAngle S)).contDiff.contDiffAt))

theorem Chart.traced :
    Cost (fun y => diag (u.Y y)) (3*(2*u.M)) := by
  simpa only [pair_delta] using u.regular.cost.trace

theorem Chart.diff_of_mean {n : WithTop ℕ∞}
    (hm : ContDiff ℝ n (fun y => avg (diag (u.Y y)))) (hd : Inside s u.t d) :
    ContDiffAt ℝ n u.H d := by
  have hz : ContDiffAt ℝ n (fun y => avg (diag (u.Z y))) d :=
    hm.contDiffAt.comp d (hd.analytic.of_le le_top)
  have he : ContDiffAt ℝ n (fun y : Input S => Real.exp (2*y.1)) d :=
    (contDiffAt_const.mul contDiffAt_fst).exp
  exact contDiffAt_const.mul (coordinate_diff.add (he.mul hz))

theorem Chart.smooth_at (hd : Inside s u.t d) : ContDiffAt ℝ ∞ u.H d :=
  u.diff_of_mean u.traced.smooth_mean hd

theorem Chart.smooth :
    ∀ᶠ d in 𝓝 ((s,0,0) : Input S), ContDiffAt ℝ ∞ u.H d :=
  u.near.mono fun _ hd => u.smooth_at hd

theorem Chart.correction_smooth (hd : Inside s u.t d) (x : Point) (i j : I) :
    ContDiffAt ℝ ∞ (fun y : Input S × Point => eval y.2 (u.Z y.1 i j)) (d,x) := by
  have h : ContDiffAt ℝ ∞ (fun y : Input S × Point => (bind s u.t y.1,y.2)) (d,x) :=
    (((hd.analytic.of_le le_top).comp (d,x) contDiffAt_fst)).prodMk contDiffAt_snd
  exact (u.regular.cost i j).smooth.contDiffAt.comp (d,x) h

#print axioms Chart.smooth
#print axioms Chart.correction_smooth
end ADM.Quantum.LatticeChart
