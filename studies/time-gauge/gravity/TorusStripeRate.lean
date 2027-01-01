import TorusStripeSigns
import TorusRateRicci

/-! # A signed spatially averaged curvature clock -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 3400
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}

open Local (JointAt TensorRegular)
open EinsteinKinetic (scaled_v size T)

/-- πq minus one half of its trace, with π the true canonical density. -/
def secondForm (u : Atlas s (-4*H)) (d : State) : Tensor R :=
  let L := act (u.W d).P (u.q d)
  L - (half R * diag L) • (delta : Tensor R)

/-- This is √det(q) times the mixed extrinsic curvature. -/
theorem secondForm_eq (b : Gauge u) (d : State) :
    secondForm u d = (g (u.z d)).v • (leaf b d).A := by
  change secondForm u d = (leaf b d).m.v • (leaf b d).A
  rw [Leaf.A,← mul_smul,(leaf b d).m.volume,one_smul]
  rfl

/-- Density H √det(q) Rⁱⱼ Aʲᵢ, where R is the intrinsic Ricci endomorphism
and A is the mixed extrinsic curvature. The factor H fixes the orientation. -/
def integrand (u : Atlas s (-4*H)) (d : State) : R :=
  H • diag (act (mixedRicci (u.z d)) (secondForm u d))

def reading (u : Atlas s (-4*H)) (d : State) := avg (integrand u d)

theorem reading_zero (hd : Ball s u.t (data s H p)) : reading u (data s H p) = 0 := by
  rw [reading,integrand,flat_ricci hd,zero_act]; simp [diag]

theorem form_launch (b : Gauge u) (hd : Ball s u.t (data s H p)) (hp : SmallWave p) :
    secondForm u (data s H p) = Real.exp (3*s) • expansion H p := by
  rw [secondForm_eq b,mixed hd hp b,Atlas.z,show (data s H p).1 = s from rfl,
    scaled_v,core hd,HJ.origin_volume,mul_one,EinsteinKinetic.T_scale]
  rfl

theorem ricci_joint (hd : Ball s u.t d) (i j : I) :
    JointAt d (fun y => mixedRicci (u.z y) i j) := by
  have hq : TensorRegular d u.z (fun _ => metric.q) :=
    fun k l => Local.coordinate k l (fun x => u.analytic_q hd x k l)
  have hw : JointAt d (fun y => (g (u.z y)).w) := u.analytic_w hd
  have hb := Local.inverse_regular hq (Local.volume (Local.det_regular hq) hw).1
  have hr := Local.ricci_regular (Local.connection hq hb)
  have he : Local.Regular d u.z (fun _ => act metric.b (ricci region.space metric.G) i j) := by
    unfold act
    apply Local.Regular.sum
    intro k
    exact (hb i k).mul (hr k j)
  simpa only [act,map_sum,map_mul,read_b,read_ricci,mixedRicci] using he.read

private theorem joint_sum {f : State → I → R}
    (h : ∀ i, JointAt d (fun y => f y i)) : JointAt d (fun y => ∑ i, f y i) := by
  simp only [I,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem form_joint (hd : Ball s u.t d) (i j : I) :
    JointAt d (fun y => secondForm u y i j) := by
  have hq (k l : I) : JointAt d (fun y => u.q y k l) := fun x => u.analytic_q hd x k l
  have hP (k l : I) : JointAt d (fun y => (u.W y).P k l) := fun x => u.analytic_W hd x k l
  have hl (k l : I) : JointAt d (fun y => act (u.W y).P (u.q y) k l) :=
    joint_sum (fun n => (hP k n).mul (hq n l))
  have hh : JointAt d (fun _ => half R) := by
    intro x
    change AnalyticAt ℝ (fun _ => (1/2:ℝ)) (d,x)
    exact analyticAt_const
  have hd' : JointAt d (fun _ => (delta : Tensor R) i j) := by
    unfold delta
    split <;> first | exact JointAt.one | exact JointAt.zero
  exact (hl i j).sub ((hh.mul (joint_sum fun k => hl k k)).mul hd')

theorem integrand_joint (hd : Ball s u.t d) : JointAt d (integrand u) := by
  unfold integrand diag act
  apply JointAt.scale
  apply joint_sum
  intro i
  apply joint_sum
  intro j
  exact (ricci_joint hd i j).mul (form_joint hd j i)

#print axioms secondForm_eq
#print axioms integrand_joint

end ADM.Quantum.TorusAtlas.Stripe
