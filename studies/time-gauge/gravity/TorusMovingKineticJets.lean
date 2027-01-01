import TorusMovingKineticBase
import TorusMovingCancel

/-! # Uniform spatial jets of the metric and the actual weighted lapse -/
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

namespace Kinetic

/-- The jets needed when testing the momentum divergence against a gradient. -/
structure Jets (z : Q) (a : R) (η : ℝ) : Prop where
  q : ∀ x, Cap x ((g z).q - delta) (1/256000)
  inv : ∀ x, Cap x (g z).b 2
  dq : ∀ x k, Cap x (dT chart k (g z).q) η
  ddq : ∀ x r k, Cap x (dT chart r (dT chart k (g z).q)) η
  db : ∀ x k, Cap x (dT chart k (g z).b) η
  ddb : ∀ x r k, Cap x (dT chart r (dT chart k (g z).b)) η
  weight : ∀ x, eval x a ∈ Icc (1/2:ℝ) 2
  da : ∀ x k, |eval x (chart.d k a)| ≤ η
  dda : ∀ x r k, |eval x (chart.d r (chart.d k a))| ≤ η

theorem Jets.abs {z : Q} {a : R} (h : Jets z a η) (x : Point) : |eval x a| ≤ 2 :=
  abs_le.mpr ⟨by linarith only [(h.weight x).1],(h.weight x).2⟩

theorem Jets.connection {z : Q} {a : R} (h : Jets z a η) (hη : η ≤ 2)
    (j i k : I) : Corrector.Bound True ((g z).G j i k) (36*η) :=
  levi_D_jet h.inv (fun x r => (h.db x r).le hη) h.dq h.ddq j i k

private theorem second {A : Input → Tensor R}
    (h : ∀ i j, JointAt (center s) (fun z => A z i j))
    (hz : ∀ i j k, chart.d k (A (center s) i j) = 0) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (center s), ∀ x r k, Cap x (dT chart r (dT chart k (A z))) ε := by
  have ht (k : I) := tensor_grad_small (A:=fun z => dT chart k (A z))
    (fun i j => (h i j).d k)
    (fun i j r => by change chart.d r (chart.d k (A (center s) i j)) = 0; rw [hz,map_zero]) he
  filter_upwards [eventually_all.mpr ht] with z hp x r k i j
  exact hp k x i j r

theorem near (b : Gauge u) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (center s), Jets (u.core z) (coefficient b z) ε := by
  have hq : ∀ i j k, chart.d k ((g (u.core (center s))).q i j) = 0 := by
    intro i j k
    rw [q_center]
    unfold delta
    split <;> simp
  have hq' := second (A:=fun z => (g (u.core z)).q) (joint_q u) hq he
  have hb' := second (A:=fun z => (g (u.core z)).b) (joint_b u)
    (TorusStaticKin.inverse_constant _ hq) he
  have hw (k : I) := field_small ((joint_coefficient b).d k)
    (by rw [coefficient_center]; simp) he
  have hw' (r k : I) := field_small (((joint_coefficient b).d k).d r)
    (by rw [coefficient_center]; simp) he
  filter_upwards [metric_jets u he,q_grad_small u he,hq',hb',coefficient_near b,
    eventually_all.mpr hw,eventually_all.mpr fun r => eventually_all.mpr (hw' r)]
      with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁.1,gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse h₁.1),
    (fun x k i j => h₂ x i j k),h₃,h₁.2,h₄,h₅,(fun x k => h₆ k x),fun x r k => h₇ r k x⟩

#print axioms Jets.connection
#print axioms near
end Kinetic
end ADM.Quantum.Motion.Moving
