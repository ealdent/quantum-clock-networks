import TorusMovingScalarJoint

/-! # Uniform control of both orders of a two-endpoint first jet -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}

namespace Scalar

private theorem bounded {F : Duo → R} (h : Joint s F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s), ∀ x, |eval x (F p)| ≤ C := by
  obtain ⟨K,hK,hL⟩ := h.lip
  obtain ⟨D,hD⟩ := LatticeShear.fixed_bound (F (diagonal s))
  have hd := (abs_nonneg _).trans (hD 0)
  have ht : Tendsto (fun p => (p,diagonal s)) (𝓝 (diagonal s))
      (𝓝 (diagonal s,diagonal s)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have hn : ∀ᶠ p in 𝓝 (diagonal s), ‖p - diagonal s‖ < 1 := by
    exact (show Continuous (fun p => ‖p - diagonal s‖) by fun_prop).continuousAt.eventually
      (p:=fun y => y < 1) (gt_mem_nhds (by simp))
  refine ⟨K+D,by positivity,?_⟩
  filter_upwards [ht.eventually hL,hn] with p hp hb x
  rw [← sub_add_cancel (F p) (F (diagonal s)),map_add]
  exact (abs_add_le _ _).trans (add_le_add
    ((hp x).trans (mul_le_of_le_one_right hK.le hb.le)) (hD x))

private abbrev Index := I × I × Option I

private def jet (T : Duo → Tensor R) (i : Index) (p : Duo) : R :=
  match i.2.2 with
  | none => T p i.1 i.2.1
  | some k => chart.d k (T p i.1 i.2.1)

private theorem joint_jet {T : Duo → Tensor R}
    (h : ∀ i j, Joint s (fun p => T p i j)) (t : Index) : Joint s (jet T t) := by
  rcases t with ⟨i,j,_|k⟩
  · exact h i j
  exact (h i j).d k

theorem tensor_bounded {T : Duo → Tensor R}
    (h : ∀ i j, Joint s (fun p => T p i j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s),
      (∀ x, Cap x (T p) K) ∧ (∀ x r, Cap x (dT chart r (T p)) K) := by
  choose C hC ht using fun t => bounded (joint_jet h t)
  have e t := single_le_sum (s:=univ) (f:=C) (fun i _ => (hC i).le) (mem_univ t)
  refine ⟨∑ i, C i,sum_pos (fun i _ => hC i) univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr ht] with p hp
  exact ⟨fun x i j => (hp (i,j,none) x).trans (e _),
    fun x r i j => (hp (i,j,some r) x).trans (e _)⟩

theorem tensor_lipschitz {T : Duo → Tensor R}
    (h : ∀ i j, Joint s (fun p => T p i j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      (∀ x, Cap x (T p.1 - T p.2) (K * ‖p.1-p.2‖)) ∧
      (∀ x r, Cap x (dT chart r (T p.1 - T p.2)) (K * ‖p.1-p.2‖)) := by
  choose C hC ht using fun t => (joint_jet h t).lip
  have e t := single_le_sum (s:=univ) (f:=C) (fun i _ => (hC i).le) (mem_univ t)
  refine ⟨∑ i, C i,sum_pos (fun i _ => hC i) univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr ht] with p hp
  have hh t x := (hp t x).trans (mul_le_mul_of_nonneg_right (e t) (norm_nonneg _))
  refine ⟨fun x i j => hh (i,j,none) x,?_⟩
  intro x r i j
  simp only [dT,Pi.sub_apply,map_sub]
  simpa only [jet,map_sub] using hh (i,j,some r) x

end Scalar

theorem scalarA_lip (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      (∀ x, Cap x (scalarA u p.1.1 p.1.2 - scalarA u p.2.1 p.2.2) (K * ‖p.1-p.2‖)) ∧
      (∀ x r, Cap x (dT chart r (scalarA u p.1.1 p.1.2 - scalarA u p.2.1 p.2.2))
        (K * ‖p.1-p.2‖)) :=
  Scalar.tensor_lipschitz (T:=fun p => scalarA u p.1 p.2) (Scalar.joint_A u)

#print axioms Scalar.tensor_bounded
#print axioms scalarA_lip

end ADM.Quantum.Motion.Moving
