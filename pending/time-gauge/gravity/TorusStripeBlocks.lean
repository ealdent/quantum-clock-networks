import TorusStripeLaunch

/-! # Curvature components at a flat launch with spatially constant lapse -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}


theorem switch (F : ℝ → Leaf) (i j k l : Axis) :
    riemann F i j l k = -riemann F i j k l := by
  have e (a : Axis) : (F 0).bracket a l k = -(F 0).bracket a k l := by
    rw [← Leaf.torsion,← Leaf.torsion]; abel
  rw [riemann,riemann,neg_add,← sum_neg_distrib]
  refine congrArg₂ (· + ·) (by abel) (sum_congr rfl fun a _ => ?_)
  rw [e]; ring

theorem switch_components (H : ℝ) (F : ℝ → Leaf) (x : Point) (i j k l : Axis) :
    components H F x i j l k = -components H F x i j k l := by
  rw [components,components,switch,map_neg]; ring

theorem repeat_components (H : ℝ) (F : ℝ → Leaf) (x : Point) (i j k : Axis) :
    components H F x i j k k = 0 := by
  rw [components,Spacetime.repeat_zero,map_zero,sub_self,mul_zero,sub_zero]

namespace Launch
variable (h : Launch s H p F)
include h

theorem lower (i j : I) :
    riemann F none (some i) none (some j) =
      constField (3*(-4*H)^2/16) * (F 0).m.q j i -
      (F 0).S * (F 0).K j i + act (F 0).K (F 0).A j i := by
  rw [Spacetime.radial h.evo,h.spatial]
  simp

theorem upper (i j : I) :
    riemann F (some i) none none (some j) =
      constField (3*(-4*H)^2/16) * delta i j -
      (F 0).S * (F 0).A i j + act (F 0).A (F 0).A i j := by
  simp only [riemann,Spacetime.eD,Leaf.gamma,Leaf.bracket,Fintype.sum_option,
    (h.evo.shape i j).read,Leaf.aRate,h.D,act_zero,h.raised,h.flat,h.a,Pi.zero_apply,
    map_zero,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Leaf.B,transpose,act,
    zero_mul,mul_zero,sub_zero,zero_add,mul_add,sum_add_distrib,sum_sub_distrib]
  simp only [mul_comm,sum_const_zero]
  abel

theorem all_spatial (i j k l : I) :
    riemann F (some i) (some j) (some k) (some l) =
      (F 0).K l j * (F 0).A i k - (F 0).K k j * (F 0).A i l := by
  simp [riemann,Spacetime.eD,Leaf.gamma,Leaf.bracket,h.flat,Fintype.sum_option]

theorem mixed_A (i k l : I) :
    riemann F (some i) none (some k) (some l) =
      chart.d k ((F 0).A i l) - chart.d l ((F 0).A i k) := by
  simp [riemann,Spacetime.eD,Leaf.gamma,Leaf.bracket,h.flat,Fintype.sum_option]

theorem mixed_K (j k l : I) :
    riemann F none (some j) (some k) (some l) =
      chart.d k ((F 0).K l j) - chart.d l ((F 0).K k j) := by
  simp [riemann,Spacetime.eD,Leaf.gamma,Leaf.bracket,h.flat,Fintype.sum_option]

theorem mixed_B (i j l : I) :
    riemann F (some i) (some j) none (some l) =
      Spacetime.nD (F 0) (fun t => (F t).m.G i l j) - chart.d l ((F 0).B i j) := by
  simp [riemann,Spacetime.eD,Leaf.gamma,Leaf.bracket,h.flat,h.a,h.raised,Fintype.sum_option]

end Launch

#print axioms Launch.upper
#print axioms Launch.mixed_B

end ADM.Quantum.TorusAtlas.Stripe
