import TorusMovingCurvJet

/-! # The smeared density as a smooth function of the real first jet

Only the first two slots change in the Taylor displacement. Both the
lapse and its three first partial derivatives belong to the base point.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Curv
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball Gauge frame)
open EinsteinVertex (gradient raised)
open Taylor (point)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open LatticeReduced (connectionLinear)
variable {s c : ℝ} {u : Atlas s c} {d z : Input}

abbrev Block := Tensor ℝ × Connection ℝ × ℝ × Vec ℝ

def origin : Block := (delta,0,1,0)

def inverse (q : Tensor ℝ) : Tensor ℝ :=
  invMetric q (Real.sqrt (det q))⁻¹

def density (q : Tensor ℝ) : Tensor ℝ := Real.sqrt (det q) • inverse q

def gamma (q : Tensor ℝ) (H : Connection ℝ) : Connection ℝ :=
  raised (inverse q) (EinsteinVertex.first (1/2) H)

def F (p : Block) : ℝ := form (density p.1) (gamma p.1 p.2.1) p.2.2.1 p.2.2.2

private theorem cof_smooth : ContDiff ℝ 3 (cof (R:=ℝ)) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [cof] <;> fun_prop

private theorem geometry_smooth {q : Tensor ℝ} (hq : 0 < det q) :
    ContDiffAt ℝ 3 inverse q ∧ ContDiffAt ℝ 3 density q := by
  have hd : ContDiffAt ℝ 3 (det (R:=ℝ)) q := by unfold det; fun_prop
  have hv := hd.sqrt hq.ne'
  have hw := hv.inv (Real.sqrt_pos.mpr hq).ne'
  have hi : ContDiffAt ℝ 3 inverse q := (hw.mul hw).smul cof_smooth.contDiffAt
  exact ⟨hi,hv.smul hi⟩

private theorem connection_smooth :
    ContDiff ℝ 3 (fun p : Tensor ℝ × Connection ℝ =>
      raised p.1 (EinsteinVertex.first (1/2) p.2)) := by
  unfold raised EinsteinVertex.first
  fun_prop

private theorem form_smooth :
    ContDiff ℝ 3 (fun p : Block => form p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [form,EinsteinVertex.contract_eq,dot,top,applyVec,trace,diag,slice,pair,Pi.sub_apply]
  fun_prop

theorem F_smooth {p : Block} (h : 0 < det p.1) : ContDiffAt ℝ 3 F p := by
  obtain ⟨hi,hd⟩ := geometry_smooth h
  have hc : ContDiffAt ℝ 3 (fun y : Block => gamma y.1 y.2.1) p :=
    connection_smooth.contDiffAt.comp p ((hi.comp p contDiffAt_fst).prodMk
      (contDiffAt_fst.comp p contDiffAt_snd))
  exact form_smooth.contDiffAt.comp p ((hd.comp p contDiffAt_fst).prodMk
    (hc.prodMk (contDiffAt_snd.comp p contDiffAt_snd)))

theorem F_center : ContDiffAt ℝ 3 F origin :=
  F_smooth (by simp [origin,det,delta])

/-- The spatial jet of an increment, with no motion in the weight slots. -/
def step (Y : Tensor R) (x : Point) : Block :=
  (point x Y,fun k => point x (dT chart k Y),0,0)

def data (w : Q) (f : R) (x : Point) : Block :=
  (point x (g w).q,fun k => point x (dT chart k (g w).q),eval x f,
    fun k => eval x (chart.d k f))

def base (w : Q) (x : Point) : Block := (point x (g w).q,0,1,0)

theorem data_pos (w : Q) (f : R) (x : Point) : 0 < det (data w f x).1 := by
  rw [data,Taylor.eval_det]
  exact (admissible w).2.2.2 x

theorem inverse_point (w : Q) (x : Point) :
    inverse (point x (g w).q) = point x (g w).b := by
  change _ = point x (invMetric (g w).q (g w).w)
  have he (i j : I) : cof (point x (g w).q) i j = eval x (cof (g w).q i j) := by
    fin_cases i <;> fin_cases j <;> simp [cof,point]
  rw [inverse,Taylor.eval_det]
  change invMetric (point x (g w).q) (eval x (g w).v)⁻¹ = _
  rw [← Osgood.Static.inv_density]
  funext i j
  simp only [invMetric,Pi.smul_apply,smul_eq_mul,he,point,map_mul]

theorem density_point (w : Q) (x : Point) :
    density (point x (g w).q) = point x (g w).dens := by
  rw [density,Taylor.eval_det,inverse_point]
  funext i j
  simp only [Metric.dens,Pi.smul_apply,smul_eq_mul,point,map_mul]
  rfl

theorem gamma_point (w : Q) (Y : Tensor R) (x : Point) :
    gamma (point x (g w).q) (fun k => point x (dT chart k Y)) =
      fun k => point x (raised (g w).b (connectionLinear Y) k) := by
  rw [gamma,inverse_point]
  funext k i j
  simp only [raised,connectionLinear,EinsteinVertex.first,gradient,point,map_sum,
    map_mul,map_add,map_sub,show eval x (half R) = 1/2 from rfl]

theorem eval_smeared (w : Q) (f : R) (x : Point) :
    eval x (smeared w f) = F (data w f x) := by
  rw [F,data,density_point,gamma_point]
  have hv : raised (g w).b (connectionLinear (g w).q) = (g w).G := rfl
  rw [hv]
  simp only [smeared,form,EinsteinVertex.contract_eq,dot,grad,point,top,
    applyVec,trace,diag,slice,pair,Pi.sub_apply,map_sub,map_mul,map_sum]

#print axioms F_smooth
#print axioms F_center
#print axioms data_pos
#print axioms inverse_point
#print axioms density_point
#print axioms gamma_point
#print axioms eval_smeared
end ADM.Quantum.Motion.Moving.Curv
