import TorusMovingBendBase
import TorusMetricUnique
import TorusRateInput

/-! # The actual normalized lapse and shift at the central chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid)
open TorusLapse (Cap)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {s c ε : ℝ} {u : Atlas s c} {d z : Input}

theorem gauge_center (b : Gauge u) :
    b.N (center s) = (-4/c:ℝ) • (1:R) ∧ b.shift (center s) = 0 := by
  have hr : TorusAtlas.residual u (center s) ((-4/c:ℝ) • (1:R)) 0 = 0 := by
    have h₁ : TorusMetric.drift s (u.core (center s)) 0 = 0 := by
      funext i j
      simp [TorusMetric.drift,TorusMetric.bend,TorusMetric.normal,ADM.both,pair]
    have h₂ : lie chart (0 : Vec R) (delta : Tensor R) = 0 := by
      funext i j; simp [lie]
    rw [TorusAtlas.residual,P_center,← u.metric,q_center,h₂,add_zero,
      show (center s).1 = s from rfl,h₁,add_zero,smul_assoc,one_smul,smul_smul,
      show (-4/c)*(-c/2) = 2 from by have := u.branch; field_simp; ring,sub_self]
  have hf : LatticeAtlas.Free (TorusAtlas.residual u (center s) ((-4/c:ℝ) • (1:R)) 0) := by
    rw [hr]
    simpa only [map_zero] using TorusAtlas.frame_free 0
  obtain ⟨h₁,h₂⟩ := (b.mean_zero_unique (center_ball u) _ _ (by simp)).mp hf
  exact ⟨h₁.symm,h₂.symm⟩

theorem mass_center (b : Gauge u) : mass b (center s) = 1 := by
  rw [mass,(gauge_center b).1,smul_smul]
  have hc := u.branch
  rw [show -c / 4 * (-4 / c) = 1 from by field_simp,one_smul]

theorem sigma_center (b : Gauge u) : sigma b (center s) = 0 := by
  rw [sigma,mass_center,sub_self,smul_zero]

theorem wind_center (b : Gauge u) : wind b (center s) = 0 := by
  rw [wind,(gauge_center b).2,smul_zero]

theorem joint_lapse (b : Gauge u) : JointAt (center s) b.N :=
  weaken_joint (F:=fun y => TorusLapse.lapse c (b.f (TorusAtlas.param s u.t y)))
    (b.N_joint (center_ball u).relaxed)

theorem joint_shift (b : Gauge u) (j : I) : JointAt (center s) (fun z => b.shift z j) :=
  weaken_joint (F:=fun y => b.V (TorusAtlas.param s u.t y) j) fun x =>
    (u.analytic_record (b.cost.shift j) (center_ball u).relaxed x).analyticAt

theorem joint_mass (b : Gauge u) : JointAt (center s) (mass b) :=
  (joint_lapse b).scale _

theorem joint_sigma (b : Gauge u) : JointAt (center s) (sigma b) := by
  intro x
  have he : ContDiffAt ℝ ω (fun t : Input × Point => 2 * exp t.1.1 * (-c/4))
      (center s,x) := by fun_prop
  simp only [sigma,map_smul,smul_eq_mul]
  exact he.analyticAt.mul ((JointAt.one.sub (joint_mass b)) x)

theorem joint_wind (b : Gauge u) (j : I) :
    JointAt (center s) (fun z => wind b z j) := by
  intro x
  have he : ContDiffAt ℝ ω (fun t : Input × Point => exp t.1.1 * (-c/4))
      (center s,x) := by fun_prop
  simp only [wind,Pi.smul_apply,map_smul,smul_eq_mul]
  exact he.analyticAt.mul (joint_shift b j x)

#print axioms gauge_center
#print axioms mass_center
#print axioms sigma_center
#print axioms wind_center
#print axioms joint_lapse
#print axioms joint_shift
#print axioms joint_mass
#print axioms joint_sigma
#print axioms joint_wind
end ADM.Quantum.Motion.Moving
