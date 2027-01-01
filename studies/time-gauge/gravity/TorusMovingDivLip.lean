import TorusMovingDivLocal

/-! # Uniform coefficient estimates for the divergence secant -/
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

open TorusAtlas.Local (JointAt)

theorem grad_lip {T : Input → Tensor R}
    (h : ∀ i j, JointAt (center s) (fun d => T d i j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s),
      GradCap (T p.1 - T p.2) (K * ‖p.1-p.2‖) := by
  choose k hk ht using fun i : I => tensor_lip (A:=fun d => dT chart i (T d))
    (fun j l => (h j l).d i)
  refine ⟨∑ i, k i,Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr ht] with p hp x i
  rw [dT_sub]
  exact (hp i x).le (mul_le_mul_of_nonneg_right (Finset.single_le_sum (s:=Finset.univ)
    (f:=k) (fun j _ => (hk j).le) (Finset.mem_univ i)) (norm_nonneg _))

theorem uniform_lip (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s),
      First (u.P p.1-u.P p.2) (K*‖p.1-p.2‖) ∧
      GradCap ((g (u.core p.1)).q - (g (u.core p.2)).q) (K*‖p.1-p.2‖) ∧
      ∀ x, Cap x ((g (u.core p.1)).b - (g (u.core p.2)).b) (K*‖p.1-p.2‖) := by
  obtain ⟨k₁,h₁,hp⟩ := P_lip u
  obtain ⟨k₂,h₂,hd⟩ := grad_lip (T:=u.P) (joint_P u)
  obtain ⟨k₃,h₃,hq⟩ := grad_lip (T:=fun d => (g (u.core d)).q) (joint_q u)
  obtain ⟨k₄,h₄,hb⟩ := b_lip u
  refine ⟨k₁+k₂+k₃+k₄,by positivity,?_⟩
  filter_upwards [hp,hd,hq,hb] with p hp hd hq hb
  have e (r : ℝ) (hr : r ≤ k₁+k₂+k₃+k₄) := mul_le_mul_of_nonneg_right hr (norm_nonneg (p.1-p.2))
  exact ⟨⟨fun x => (hp x).le (e _ (by linarith)),hd.weaken (e _ (by linarith))⟩,
    hq.weaken (e _ (by linarith)),fun x => (hb x).le (e _ (by linarith))⟩

theorem secant_estimate (hd : Ball s u.t d) (hz : Ball s u.t z)
    (hd' : Ball s u.t d') (hz' : Ball s u.t z')
    (hp : First (u.P d) 1) (hy : GradCap (g (u.core z)).q 1)
    (hP : First (u.P d' - u.P d) n)
    (hY : GradCap ((g (u.core z')).q - (g (u.core z)).q) n)
    (hA : ∀ x, Cap x ((g (u.core z')).b - (g (u.core z)).b) n)
    (ha : ∀ x, Cap x (g (u.core z')).b 2) (ht : GradCap (g (u.core z')).q m)
    (hX : displacement d' z' = displacement d z) :
    W (divT chart (momentum u d' z' - momentum u d z)) ≤
      729*m*M (momentum u d' z' - momentum u d z) +
      (2187/2)*n*(H1 (displacement d z) + M (momentum u d z)) := by
  rw [div_sub,flat_eq hd' hz',flat_eq hd hz,hX]
  exact matrix_secant hP hY hA ha ht hp hy _ _ _

#print axioms uniform_lip
#print axioms secant_estimate

end Div
end ADM.Quantum.Motion.Moving
