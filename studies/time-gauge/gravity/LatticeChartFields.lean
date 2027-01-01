import LatticeChartAnalytic
import LatticeChartOrigin

/-! # Real analyticity of the physical metric and the entire momentum density -/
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

theorem covector_cof (z : Q) (i j : I) :
    (volumeCovector z 1).1 i j = half R * (g z).w * cof (g z).q i j := by
  change 1 * half R * (g z).v * ((g z).w * (g z).w * cof (g z).q i j) = _
  calc
    _ = half R * ((g z).v * (g z).w) * (g z).w * cof (g z).q i j := by ring
    _ = _ := by rw [(g z).volume,mul_one]

theorem Chart.cofactor (i j : I) :
    Cost (fun y => cof (g (boxZ S u.t y)).q i j) 8 := by
  have h := u.bounds.q
  have e (a b c d e f k l : I) : Cost (fun y =>
      (g (boxZ S u.t y)).q a b * (g (boxZ S u.t y)).q c d -
      (g (boxZ S u.t y)).q e f * (g (boxZ S u.t y)).q k l) 8 :=
    (((h a b).mul (h c d)).sub ((h e f).mul (h k l))).mono (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [cof] <;> exact e _ _ _ _ _ _ _ _

theorem Chart.covector (i j : I) :
    Cost (fun y => (volumeCovector (boxZ S u.t y) 1).1 i j) 8 := by
  simp only [covector_cof]
  exact (((Cost.real (1/2)).mul u.bounds.inv).mul (u.cofactor i j)).mono (by norm_num)

theorem Chart.analytic_record {F : Input S → R} {r : ℝ} (h : Cost F r) (hd : Inside s u.t d)
    (x : Point) :
    ContDiffAt ℝ ω (fun y : Input S × Point => eval y.2 (F (bind s u.t y.1))) (d,x) := by
  have hr : ContDiffAt ℝ ω (fun y : Input S × Point => (bind s u.t y.1,y.2)) (d,x) :=
    (hd.analytic.comp (d,x) contDiffAt_fst).prodMk contDiffAt_snd
  exact h.analytic.contDiffAt.comp (d,x) hr

theorem Chart.analytic_Z (hd : Inside s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 (u.Z y.1 i j)) (d,x) :=
  (u.analytic_record (u.regular.cost i j) hd x).analyticAt

theorem Chart.analytic_q (hd : Inside s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 (u.q y.1 i j)) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : Input S × Point => Real.exp (2*y.1.1)) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).exp
  have hq := u.analytic_record (u.bounds.q i j) hd x
  change AnalyticAt ℝ (fun y : Input S × Point => eval y.2
    (Real.exp (2*y.1.1) • (g (u.core y.1)).q i j)) (d,x)
  simp only [map_smul,smul_eq_mul]
  exact (he.mul hq).analyticAt

theorem Chart.analytic_P (hd : Inside s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 (u.P y.1 i j)) (d,x) := by
  have hr := u.analytic_record ((u.bounds.data i j).add (u.regular.cost i j)) hd x
  apply hr.analyticAt.congr
  filter_upwards [continuousAt_fst.tendsto.eventually hd.nhds] with y hy
  simp only [Pi.add_apply,boxP,hy.prepare,Chart.P,Chart.Z]

theorem Chart.analytic_W (hd : Inside s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : Input S × Point => eval y.2 ((u.W y.1).P i j)) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : Input S × Point => Real.exp y.1.1) (d,x) :=
    (contDiffAt_fst.comp (d,x) contDiffAt_fst).exp
  have hv := u.analytic_record (u.covector i j) hd x
  have h (d : Input S) : (u.W d).P =
      c • Real.exp d.1 • (volumeCovector (u.core d) 1).1 + u.P d := by
    change c • (volumeCovector (HJ.rescale (2*d.1) (u.core d)) 1).1 + u.P d = _
    rw [scale_volume_gradient]
  simp only [h,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
  exact (contDiffAt_const.mul (he.mul hv) |>.add
    ((u.analytic_P hd x i j).contDiffAt (n:=ω))).analyticAt

#print axioms Chart.analytic_q
#print axioms Chart.analytic_W
end ADM.Quantum.LatticeChart
