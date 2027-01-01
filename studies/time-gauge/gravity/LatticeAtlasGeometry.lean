import LatticeAtlasAnalytic
import LatticeAtlasFields
import LatticeChartFields

/-! # Joint real analyticity in space and all the physical coefficients -/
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

variable (u : Atlas s c)

theorem Atlas.cofactor (i j : I) :
    Cost (fun y => cof (g (rawQ u.h u.t y)).q i j) 8 := by
  have h := u.bounds.q
  have e (a b c d e f k l : I) : Cost (fun y =>
      (g (rawQ u.h u.t y)).q a b * (g (rawQ u.h u.t y)).q c d -
      (g (rawQ u.h u.t y)).q e f * (g (rawQ u.h u.t y)).q k l) 8 :=
    (((h a b).mul (h c d)).sub ((h e f).mul (h k l))).mono (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [cof] <;> exact e _ _ _ _ _ _ _ _

theorem Atlas.covector (i j : I) :
    Cost (fun y => (volumeCovector (rawQ u.h u.t y) 1).1 i j) 8 := by
  simp only [covector_cof]
  exact (((Cost.real (1/2)).mul u.bounds.inv).mul (u.cofactor i j)).mono (by norm_num)

theorem Atlas.analytic_record {F : State → R} {r : ℝ} (h : Cost F r) (hd : Ball s u.t d)
    (x : Point) :
    ContDiffAt ℝ ω (fun y : State × Point => eval y.2 (F (param s u.t y.1))) (d,x) := by
  have hr : ContDiffAt ℝ ω (fun y : State × Point => (param s u.t y.1,y.2)) (d,x) :=
    (hd.analytic.comp (d,x) contDiffAt_fst).prodMk contDiffAt_snd
  exact h.analytic.contDiffAt.comp (d,x) hr

theorem Atlas.analytic_Z (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (u.Z y.1 i j)) (d,x) :=
  (u.analytic_record (u.regular.cost i j) hd x).analyticAt

theorem Atlas.analytic_q (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (u.q y.1 i j)) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp (2*y.1.1)) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).exp
  have hq := u.analytic_record (u.bounds.q i j) hd x
  change AnalyticAt ℝ (fun y : State × Point => eval y.2
    (Real.exp (2*y.1.1) • (g (u.core y.1)).q i j)) (d,x)
  simp only [map_smul,smul_eq_mul]
  exact (he.mul hq).analyticAt

theorem Atlas.analytic_P (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (u.P y.1 i j)) (d,x) := by
  have hr := u.analytic_record ((u.bounds.data i j).add (u.regular.cost i j)) hd x
  apply hr.analyticAt.congr
  filter_upwards [continuousAt_fst.tendsto.eventually hd.nhds] with y hy
  simp only [Pi.add_apply,hy.momentum,Atlas.P,Atlas.Z,Atlas.K]

theorem Atlas.analytic_W (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 ((u.W y.1).P i j)) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp y.1.1) (d,x) :=
    (contDiffAt_fst.comp (d,x) contDiffAt_fst).exp
  have hv := u.analytic_record (u.covector i j) hd x
  have h (d : State) : (u.W d).P =
      c • Real.exp d.1 • (volumeCovector (u.core d) 1).1 + u.P d := by
    change c • (volumeCovector (HJ.rescale (2*d.1) (u.core d)) 1).1 + u.P d = _
    rw [scale_volume_gradient]
  simp only [h,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
  exact (contDiffAt_const.mul (he.mul hv) |>.add
    ((u.analytic_P hd x i j).contDiffAt (n:=ω))).analyticAt

#print axioms Atlas.analytic_q
#print axioms Atlas.analytic_W
end ADM.Quantum.LatticeAtlas
