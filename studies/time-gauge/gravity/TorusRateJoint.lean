import TorusMetricClock

/-! # Analytic dependence of spatial derivatives of periodic field families -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Local
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli.Hamilton.Force (density)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {a : State} {z : State → Q} {u v : State → R} {f g : State → L}

def JointAt (a : State) (u : State → R) : Prop :=
  ∀ x, AnalyticAt ℝ (fun t : State × Point => eval t.2 (u t.1)) (a,x)

theorem JointAt.add (hu : JointAt a u) (hv : JointAt a v) :
    JointAt a (fun s => u s + v s) := by
  intro x
  simp only [map_add]
  exact (hu x).add (hv x)

theorem JointAt.mul (hu : JointAt a u) (hv : JointAt a v) :
    JointAt a (fun s => u s * v s) := by
  intro x
  simp only [map_mul]
  exact (hu x).mul (hv x)

theorem JointAt.neg (hu : JointAt a u) : JointAt a (fun s => -u s) := by
  intro x
  simp only [map_neg]
  exact (hu x).neg

theorem JointAt.sub (hu : JointAt a u) (hv : JointAt a v) :
    JointAt a (fun s => u s - v s) := by
  simp only [sub_eq_add_neg]
  exact hu.add hv.neg

theorem JointAt.scale (hu : JointAt a u) (r : ℝ) : JointAt a (fun s => r • u s) := by
  intro x
  simp only [map_smul,smul_eq_mul]
  exact analyticAt_const.mul (hu x)

theorem JointAt.one : JointAt a (fun _ => 1) := by
  intro x
  simp only [map_one]
  exact analyticAt_const

theorem JointAt.zero : JointAt a (fun _ => 0) := by
  intro x
  simp only [map_zero]
  exact analyticAt_const

theorem JointAt.pow (hu : JointAt a u) (n : ℕ) : JointAt a (fun s => u s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (JointAt.one (a:=a))
  | succ n ih => simp only [pow_succ]; exact ih.mul hu

theorem JointAt.d (hu : JointAt a u) (i : I) :
    JointAt a (fun s => chart.d i (u s)) := by
  intro x
  let G := fun y : State × Point => fun z : Point => eval z (u y.1)
  have hG : ContDiffAt ℝ ω (Function.uncurry G) ((a,x),x) :=
    (hu x).contDiffAt.comp (f:=fun p : (State × Point) × Point => (p.1.1,p.2))
      ((a,x),x) (by fun_prop)
  have hd : ContDiffAt ℝ ω (fun y => fderiv ℝ (G y) y.2) (a,x) :=
    hG.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)
  exact (hd.clm_apply (contDiffAt_const (c:=axis i))).analyticAt

#print axioms JointAt.d

end ADM.Quantum.TorusAtlas.Local
