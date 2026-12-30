import TorusModuliChart
import LatticeChartFields

/-! # Real analyticity of the scale Hamiltonian and reconstructed fields -/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter LatticeLift
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeChart (Cost Mat Mcost)
variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

theorem coordPair_analytic (d : Input S) :
    ContDiffAt ℝ ω (fun y : Input S => coordPair y.2.2 y.2.1) d := by
  have hw := (LatticeChart.coordinate_diff (n := ω) (d := waves S d)).comp d
    (waves S).contDiff.contDiffAt
  have hh : ContDiffAt ℝ ω (fun y : Input S => ∑ i, y.2.2.1 i * y.2.1.1 i) d := by
    refine ContDiffAt.sum fun i _ => ?_
    let k := (ContinuousLinearMap.proj i : Hom →L[ℝ] ℝ).comp (homAngle S)
    exact (k.comp (pAngle S)).contDiff.contDiffAt.mul (k.comp (xAngle S)).contDiff.contDiffAt
  exact hh.add hw

theorem Chart.analytic_at (hd : Inside s u.t d) : AnalyticAt ℝ u.H d := by
  have hm : Cost (fun y => diag (u.Y y)) (3*(2*u.M)) := by
    simpa only [pair_delta] using u.regular.cost.trace
  have hz : ContDiffAt ℝ ω (fun y => avg (diag (u.Z y))) d :=
    hm.analytic_mean.contDiffAt.comp d hd.analytic
  have he : ContDiffAt ℝ ω (fun y : Input S => Real.exp (2*y.1)) d :=
    (contDiffAt_const.mul contDiffAt_fst).exp
  exact (contDiffAt_const.mul ((coordPair_analytic d).add (he.mul hz))).analyticAt

theorem Chart.analytic : ∀ᶠ d in 𝓝 ((s,0,0) : Input S), AnalyticAt ℝ u.H d :=
  u.near.mono fun _ hd => u.analytic_at hd

private theorem analytic_record {F : Input S → R} {r : ℝ} (h : Cost F r)
    {t : ℝ} (hd : Inside s t d) (x : Point) :
    ContDiffAt ℝ ω (fun y : Input S × Point => eval y.2 (F (bind s t y.1))) (d,x) := by
  have hr : ContDiffAt ℝ ω (fun y : Input S × Point => (bind s t y.1,y.2)) (d,x) :=
    (hd.analytic.comp (d,x) contDiffAt_fst).prodMk contDiffAt_snd
  exact h.analytic.contDiffAt.comp (d,x) hr

theorem Chart.analytic_Z (hd : Inside s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 (u.Z y.1 i j)) (d,x) :=
  (analytic_record (u.regular.cost i j) hd x).analyticAt

theorem Chart.analytic_q (hd : Inside s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 (u.q y.1 i j)) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : Input S × Point => Real.exp (2*y.1.1)) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).exp
  change AnalyticAt ℝ (fun y : Input S × Point => eval y.2
    (Real.exp (2*y.1.1) • (g (u.core y.1)).q i j)) (d,x)
  simp only [map_smul,smul_eq_mul]
  exact (he.mul (analytic_record (u.bounds.q i j) hd x)).analyticAt

theorem Chart.analytic_P (hd : Inside s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 (u.P y.1 i j)) (d,x) := by
  apply (analytic_record ((u.bounds.data i j).add (u.regular.cost i j)) hd x).analyticAt.congr
  filter_upwards [continuousAt_fst.tendsto.eventually hd.nhds] with y hy
  simp only [Pi.add_apply,hy.prepare,Chart.P,Chart.Z]

private theorem cofactor_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Mat E} (h : Mcost q 2) (i j : I) : Cost (fun y => cof (q y) i j) 8 := by
  have e (a b c d e f k l : I) : Cost (fun y =>
      q y a b * q y c d - q y e f * q y k l) 8 :=
    (((h a b).mul (h c d)).sub ((h e f).mul (h k l))).mono (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [cof] <;> exact e _ _ _ _ _ _ _ _

/-- Analyticity includes the restored volume covector in the ADM momentum. -/
theorem Chart.analytic_W (hd : Inside s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 ((u.W y.1).P i j)) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : Input S × Point => Real.exp y.1.1) (d,x) :=
    (contDiffAt_fst.comp (d,x) contDiffAt_fst).exp
  have hv : Cost (fun y => (volumeCovector (boxZ S u.t y) 1).1 i j) 8 := by
    simp only [LatticeChart.covector_cof]
    exact (((Cost.real (1/2)).mul u.bounds.inv).mul
      (cofactor_cost u.bounds.q i j)).mono (by norm_num)
  have e (v : Input S) : (u.W v).P =
      c • Real.exp v.1 • (volumeCovector (u.core v) 1).1 + u.P v := by
    change c • (volumeCovector (HJ.rescale (2*v.1) (u.core v)) 1).1 + u.P v = _
    rw [LatticeReduced.scale_volume_gradient]
  simp only [e,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
  exact (contDiffAt_const.mul (he.mul (analytic_record hv hd x)) |>.add
    ((u.analytic_P hd x i j).contDiffAt (n:=ω))).analyticAt

#print axioms Chart.analytic_at
#print axioms Chart.analytic_Z
#print axioms Chart.analytic_q
#print axioms Chart.analytic_P
#print axioms Chart.analytic_W
end ADM.Quantum.TorusModuli
