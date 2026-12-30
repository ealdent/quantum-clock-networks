import TorusAtlasInner

/-! # Analytic observables on the enlarged internal ball -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open HJ.Flow (hubble)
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
  simp only [LatticeChart.covector_cof]
  exact (((Cost.real (1/2)).mul u.bounds.inv).mul (u.cofactor i j)).mono (by norm_num)

theorem Atlas.analytic_record {F : State → R} {r : ℝ} (h : Cost F r) (hd : Ball s u.t d)
    (x : Point) :
    ContDiffAt ℝ ω (fun y : State × Point => eval y.2 (F (param s u.t y.1))) (d,x) := by
  have hr : ContDiffAt ℝ ω (fun y : State × Point => (param s u.t y.1,y.2)) (d,x) :=
    (hd.analytic.comp (d,x) contDiffAt_fst).prodMk contDiffAt_snd
  exact h.analytic.contDiffAt.comp (d,x) hr

theorem Atlas.analytic_zw (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (u.zw y.1 i j)) (d,x) :=
  (u.analytic_record (u.regular.cost i j) hd x).analyticAt

theorem Atlas.analytic_qw (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (u.qw y.1 i j)) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp (2*y.1.1)) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).exp
  have hq := u.analytic_record (u.bounds.q i j) hd x
  change AnalyticAt ℝ (fun y : State × Point => eval y.2
    (Real.exp (2*y.1.1) • (g (u.cw y.1)).q i j)) (d,x)
  simp only [map_smul,smul_eq_mul]
  exact (he.mul hq).analyticAt

theorem Atlas.analytic_pw (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (u.pw y.1 i j)) (d,x) := by
  have hr := u.analytic_record ((u.bounds.data i j).add (u.regular.cost i j)) hd x
  apply hr.analyticAt.congr
  filter_upwards [continuousAt_fst.tendsto.eventually hd.nhds] with y hy
  simp only [Pi.add_apply,hy.momentum,Atlas.pw,Atlas.zw,Atlas.kw]

theorem Atlas.analytic_πw (hd : Ball s u.t d) (x : Point) (i j : I) :
    AnalyticAt ℝ (fun y : State × Point => eval y.2 (u.πw y.1 i j)) (d,x) := by
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp y.1.1) (d,x) :=
    (contDiffAt_fst.comp (d,x) contDiffAt_fst).exp
  have hv := u.analytic_record (u.covector i j) hd x
  have h (d : State) : u.πw d =
      c • Real.exp d.1 • (volumeCovector (u.cw d) 1).1 + u.pw d := by
    change c • (volumeCovector (HJ.rescale (2*d.1) (u.cw d)) 1).1 + u.pw d = _
    rw [scale_volume_gradient]
  simp only [h,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul]
  exact (contDiffAt_const.mul (he.mul hv) |>.add
    ((u.analytic_pw hd x i j).contDiffAt (n:=ω))).analyticAt

theorem Atlas.analytic_hw (h : Ball s u.t d) : AnalyticAt ℝ u.hw d := by
  have hm := ((u.bounds.data.add u.regular.cost).pair u.bounds.q).analytic_mean
  have he : ContDiffAt ℝ ω (fun y : State => Real.exp (2*y.1)) d :=
    (contDiffAt_const.mul contDiffAt_fst).exp
  have hc : ContDiffAt ℝ ω (fun _ : State => -hubble c) d := contDiffAt_const
  have h2 : ContDiffAt ℝ ω (fun _ : State => (2:ℝ)) d := contDiffAt_const
  apply (hc.mul (h2.mul (he.mul (hm.contDiffAt.comp d h.analytic)))).analyticAt.congr
  filter_upwards [h.nhds] with y hy
  rw [Atlas.hw]
  change -hubble c * (2 * (Real.exp (2*y.1) * avg (pair
    (rawP u.k s u.t (param s u.t y) + u.zw y) (g (u.cw y)).q))) =
    -hubble c * (2 * avg (pair (u.pw y) (Real.exp (2*y.1) • (g (u.cw y)).q)))
  rw [pair_rate,map_smul,smul_eq_mul,hy.momentum]
  rfl


#print axioms Atlas.analytic_hw
#print axioms Atlas.analytic_qw
#print axioms Atlas.analytic_πw
end ADM.Quantum.TorusAtlas
