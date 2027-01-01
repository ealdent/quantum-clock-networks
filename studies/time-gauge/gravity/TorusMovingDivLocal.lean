import TorusMovingDivEstimate
import TorusMotionAbsorbTest
import TorusMotionLocal

/-! # Small first jets of the momentum and small second jets of the metric -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Wheeler
open scoped Topology
open TorusStaticKin (reduce)
open TorusLapse (Cap)
open TorusAtlas (Atlas Ball)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1150000

variable {s c ε m n : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {A B P X Y : Tensor R} {v : Vec R} {f : R}

namespace Div

theorem q_constant (u : Atlas s c) (i j k : I) :
    chart.d k ((g (u.core (center s))).q i j) = 0 := by
  rw [q_center]
  unfold delta
  split <;> simp

theorem q_second_small (u : Atlas s c) (hm : 0 < m) :
    ∀ᶠ d in 𝓝 (center s), ∀ a, H1 (dT chart a (g (u.core d)).q) ≤ m := by
  have hm' : 0 < m / 36 := by positivity
  refine eventually_all.mpr fun a => ?_
  have h₁ := q_grad_small u hm'
  have h₂ := tensor_grad_small (A:=fun d => dT chart a (g (u.core d)).q)
    (fun i j => (joint_q u i j).d a) (by
      intro i j k
      change chart.d k (chart.d a ((g (u.core (center s))).q i j)) = 0
      rw [q_constant,map_zero]) hm'
  filter_upwards [h₁,h₂] with d h h'
  exact (cap_H1 (T:=dT chart a (g (u.core d)).q) (fun x i j => h x i j a)
    (fun x k i j => h' x i j k)).trans_eq (by ring)

theorem b_small (u : Atlas s c) (hm : 0 < m) :
    ∀ᶠ d in 𝓝 (center s), GradCap (g (u.core d)).b m := by
  filter_upwards [tensor_grad_small (A:=fun d => (g (u.core d)).b) (joint_b u)
    (TorusStaticKin.inverse_constant _ (q_constant u)) hm] with d h x k i j
  exact h x i j k

theorem q_first (u : Atlas s c) (hm : 0 < m) :
    ∀ᶠ d in 𝓝 (center s), GradCap (g (u.core d)).q m := by
  filter_upwards [q_grad_small u hm] with d h x k i j
  exact h x i j k

theorem P_first (u : Atlas s c) (hm : 0 < m) :
    ∀ᶠ d in 𝓝 (center s), First (u.P d) m := by
  filter_upwards [P_small u hm,P_grad_small u hm] with d h h'
  exact ⟨h,fun x k i j => h' x i j k⟩

#print axioms q_second_small
#print axioms b_small

end Div

/-- Small covariant divergence in the weak gauge norm, including the charge mean. -/
theorem div_weak (u : Atlas s c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (center s,center s),
      let d := p.1
      let z := p.2
      let X := displacement d z
      let B := momentum u d z
      ∀ f : R, W ((g (u.core z)).divP B) ≤ ε *
        (H1 X + M (reduce (g (u.core z)).b B f) + W (grad chart f)) := by
  have hm : 0 < ε/8748 := by positivity
  filter_upwards [u.near.prod_nhds u.near,
      (Div.P_first u hm).prod_nhds (Div.q_second_small u hm),
      continuousAt_snd.eventually (q_small u (show (0:ℝ) < 1/256000 by norm_num)),
      continuousAt_snd.eventually (Div.b_small u (show (0:ℝ) < 1/64000 by norm_num))]
      with p h hj hq hb
  dsimp only
  intro f
  exact (Div.weak_estimate h.1 h.2 hj.1 hq hb hj.2 f).trans_eq
    (by rw [show 8748 * (ε/8748) = ε by ring])

/-- Small flat divergence in the strong norm for arbitrary nearby data. -/
theorem div_strong (u : Atlas s c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (center s,center s),
      let d := p.1
      let z := p.2
      let X := displacement d z
      let B := momentum u d z
      W (divT chart B) ≤ ε * (H1 X + M B) := by
  have hm : 0 < ε/729 := by positivity
  filter_upwards [u.near.prod_nhds u.near,
      (Div.P_first u hm).prod_nhds (Div.q_first u hm),
      continuousAt_snd.eventually (q_small u (show (0:ℝ) < 1/256000 by norm_num))]
      with p h hj hq
  exact (Div.strong_estimate h.1 h.2 hj.1 hj.2 (Div.inverse_cap hq)).trans_eq
    (by rw [show 729 * (ε/729) = ε by ring])

#print axioms div_weak
#print axioms div_strong

end ADM.Quantum.Motion.Moving
