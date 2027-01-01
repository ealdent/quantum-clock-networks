import TorusMovingControl
import TorusMovingBend

/-! # Kinetic density in a varying reduced Einstein chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball)
open TorusAtlas.Local (JointAt)
open TorusStaticKin (hess reduce)
open TorusLapse (Cap)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε η δ C K : ℝ} {u : Atlas s c}

def Kinetic (b : Gauge u) (d z : Input) : ℝ :=
  avg (coefficient b z * kin (g (u.core z)).q (momentum u d z) (momentum u d z))

theorem joint_coefficient (b : Gauge u) : JointAt (center s) (coefficient b) :=
  (joint_mass b).mul (joint_w u)

theorem coefficient_center (b : Gauge u) : coefficient b (center s) = 1 := by
  have hv : (g (u.core (center s))).v = 1 := by
    apply eval_ext
    intro x
    have hq : Cap x ((g (u.core (center s))).q - delta) 0 := by
      rw [q_center,sub_self]
      intro i j
      simp
    have hw := TorusStaticCurv.volume_bound hq (by norm_num)
    rw [map_sub,mul_zero] at hw
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hw)
  rw [coefficient,mass_center,one_mul]
  simpa only [hv,one_mul] using (g (u.core (center s))).volume

theorem coefficient_near (b : Gauge u) :
    ∀ᶠ z in 𝓝 (center s), ∀ x, eval x (coefficient b z) ∈ Icc (1/2:ℝ) 2 := by
  have h := field_small ((joint_coefficient b).sub JointAt.one)
    (by rw [coefficient_center,sub_self]) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h] with z hz x
  have hx := hz x
  rw [map_sub,map_one] at hx
  exact ⟨by linarith only [(abs_le.mp hx).1],by linarith only [(abs_le.mp hx).2]⟩

theorem metric_jets (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (center s),
      (∀ x, Cap x ((g (u.core z)).q - delta) (1/256000)) ∧
      ∀ x k, Cap x (dT chart k (g (u.core z)).b) ε := by
  have hq : ∀ i j k, chart.d k ((g (u.core (center s))).q i j) = 0 := by
    intro i j k
    rw [q_center]
    unfold delta
    split <;> simp
  have hi := tensor_grad_small (A:=fun z => (g (u.core z)).b)
    (joint_b u) (TorusStaticKin.inverse_constant _ hq) he
  filter_upwards [q_small u (by norm_num : (0:ℝ) < 1/256000),hi] with z h₁ h₂
  exact ⟨h₁,fun x k i j => h₂ x i j k⟩

#print axioms joint_coefficient
#print axioms coefficient_center
#print axioms coefficient_near
#print axioms metric_jets
end ADM.Quantum.Motion.Moving
