import TorusMetricUnique
import TorusSplitMotion

/-! # Changing the clock rate gives no new normal direction -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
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

variable {s c : ℝ} {d : State} {u : Atlas s c} (b : Gauge u)

def remainder (u : Atlas s c) (d : State) (a : ℝ) (N : R) (X : Vec R) :=
  N • ((-c/2:ℝ) • (delta + u.X d) + drift d.1 (u.core d) (u.P d)) +
    lie chart X (delta + u.X d) - (2*a:ℝ) • (delta + u.X d)

theorem split_lie_add (X V : Vec R) (q : Tensor R) :
    lie chart (X+V) q = lie chart X q + lie chart V q := by
  funext i j
  simp only [lie,Pi.add_apply,map_add,add_mul,mul_add,Finset.sum_add_distrib]
  abel

theorem Gauge.change (d : State) (a : ℝ) (N : R) (X : Vec R) :
    residual u d (N + (1-a) • b.N d) (X + (1-a) • b.shift d) =
      remainder u d a N X + (1-a) • b.speed d := by
  rw [Gauge.speed,residual,residual,remainder,split_lie_add,split_lie_scale]
  funext i j
  apply eval_ext
  intro y
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,
    map_mul,map_smul,map_add,map_sub]
  ring

theorem Gauge.scale_iff (hd : Ball s u.t d) (a : ℝ) (N : R) (X : Vec R) :
    Free (remainder u d a N X) ↔
      N = a • b.N d ∧ TorusLapse.Constant (X - a • b.shift d) := by
  have he := b.unique hd (N + (1-a) • b.N d) (X + (1-a) • b.shift d)
  rw [b.change] at he
  have h : Free ((1-a) • b.speed d) := (b.isFree hd).scale _
  have hx : X + (1-a) • b.shift d - b.shift d = X - a • b.shift d := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,sub_smul,one_smul]
    abel
  have hn : N + (1-a) • b.N d = b.N d ↔ N = a • b.N d := by
    rw [sub_smul,one_smul,← eq_sub_iff_add_eq]
    rw [sub_sub_cancel]
  rw [hx,hn] at he
  rw [← he]
  refine ⟨fun a => a.add h,?_⟩
  intro k
  simpa only [add_sub_cancel_right] using TorusLapse.free_difference k h

#print axioms Gauge.change
#print axioms Gauge.scale_iff

end ADM.Quantum.TorusAtlas
