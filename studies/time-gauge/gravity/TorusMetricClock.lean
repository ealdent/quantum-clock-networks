import TorusMetricSpeed
import TorusMetricCurve
import TorusMetricJets

/-! # Every normal direction preserving the clock slice, including arbitrary signed lapses -/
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

/-- A rate in the flat TT gauge, with no restriction to the weighted parameter space. -/
def Admissible (u : Atlas s c) (d : State) (r : ℝ) (N : R) (X : Vec R) : Prop :=
  ∃ A, Free A ∧ motion (u.z d) N X (u.W d).P =
    (2*r:ℝ) • u.q d + Real.exp (2*d.1) • A

theorem Gauge.lapse_shift (hd : Ball s u.t d) (r : ℝ) (N : R) (X : Vec R) :
    Admissible u d r N X ↔ N = r • b.N d ∧ TorusLapse.Constant (X - r • b.shift d) := by
  have he : motion (u.z d) N X (u.W d).P =
      (2*r:ℝ) • u.q d + Real.exp (2*d.1) • remainder u d r N X := by
    rw [Atlas.W,Atlas.z,rescaled_motion,u.metric,u.physical_metric,remainder,smul_sub,
      smul_comm (2*r:ℝ) (Real.exp (2*d.1))]
    abel
  rw [← b.scale_iff hd]
  refine ⟨?_,fun ht => ⟨_,ht,he⟩⟩
  rintro ⟨A,hA,h⟩
  have ha : remainder u d r N X = A := by
    funext i j
    apply eval_ext
    intro x
    have e := congrArg (fun v : Tensor R => eval x (v i j)) (he.symm.trans h)
    simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,add_right_inj] at e
    exact mul_left_cancel₀ (Real.exp_pos _).ne' e
  rwa [ha]

theorem Atlas.clock (u : Atlas s c) (hd : Ball s u.t d) {r : ℝ} {N : R} {X : Vec R}
    (ha : Admissible u d r N X) (hn : N ≠ 0) :
    r ≠ 0 ∧ ∀ x : Point, r * (c * eval x N) < 0 := by
  obtain ⟨b⟩ := gauge_exists u
  have he := ((b.lapse_shift hd r N X).mp ha).1
  have hr : r ≠ 0 := fun h => hn (by rw [he,h,zero_smul])
  refine ⟨hr,fun x => ?_⟩
  rw [he,map_smul,smul_eq_mul,show r*(c*(r*eval x (b.N d))) =
    r^2*(c*eval x (b.N d)) by ring]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr) (b.oriented d x)

#print axioms Gauge.lapse_shift
#print axioms Atlas.clock

end ADM.Quantum.TorusAtlas
