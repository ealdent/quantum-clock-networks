import TorusMotionFields

/-! # Uniform first differences and small spatial jets -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

theorem field_small (h : JointAt (center s) F) (hz : F (center s) = 0) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x : Point, |eval x (F d)| ≤ ε := by
  obtain ⟨C,_,hC⟩ := field_lip h
  have ht : Tendsto (fun d => (d,center s)) (𝓝 (center s)) (𝓝 (center s,center s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hn : ∀ᶠ d in 𝓝 (center s), C * ‖d - center s‖ < ε := by
    exact (show Continuous (fun d => C * ‖d - center s‖) by fun_prop).continuousAt.eventually
      (p:=fun y => y < ε) (gt_mem_nhds (by simpa using he))
  filter_upwards [ht.eventually hC, hn] with d hd hd' x
  simpa only [hz, sub_zero] using (hd x).trans hd'.le

theorem tensor_lip {A : Input → Tensor R}
    (h : ∀ i j, JointAt (center s) (fun d => A d i j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s, center s), ∀ x,
      Cap x (A p.1 - A p.2) (K * ‖p.1 - p.2‖) := by
  choose C hC hD using fun i j => field_lip (h i j)
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_pos (fun i _ =>
    Finset.sum_pos (fun j _ => hC i j) Finset.univ_nonempty) Finset.univ_nonempty, ?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hD i)] with p hp x i j
  have h₀ (i j) : 0 ≤ C i j := (hC i j).le
  refine (hp i j x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (Finset.single_le_sum (s:=Finset.univ) (f:=C i) (fun k _ => h₀ i k)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun k => ∑ l, C k l)
      (fun k _ => Finset.sum_nonneg fun l _ => h₀ k l) (Finset.mem_univ i))

theorem tensor_small {A : Input → Tensor R}
    (h : ∀ i j, JointAt (center s) (fun d => A d i j)) (hz : A (center s) = 0) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x, Cap x (A d) ε := by
  have h₁ i j := field_small (h i j) (by rw [hz]; rfl) he
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h₁ i)] with d hd x i j
  exact hd i j x

theorem tensor_grad_small {A : Input → Tensor R}
    (h : ∀ i j, JointAt (center s) (fun d => A d i j))
    (hz : ∀ i j k, chart.d k (A (center s) i j) = 0) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x i j k, |eval x (chart.d k (A d i j))| ≤ ε := by
  have h₁ i j k := field_small ((h i j).d k) (hz i j k) he
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr (h₁ i j)] with d hd x i j k
  exact hd i j k x

theorem q_lip (u : Atlas s c) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ p in 𝓝 (center s, center s), ∀ x, Cap x ((g (u.core p.1)).q - (g (u.core p.2)).q) (K * ‖p.1 - p.2‖) :=
  tensor_lip (A:=fun d => (g (u.core d)).q) (joint_q u)

theorem q_grad_small (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x i j k, |eval x (chart.d k ((g (u.core d)).q i j))| ≤ ε := by
  refine tensor_grad_small (A:=fun d => (g (u.core d)).q) (joint_q u) ?_ he
  intro i j k
  dsimp only
  rw [q_center]
  unfold delta
  split <;> simp

theorem b_lip (u : Atlas s c) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ p in 𝓝 (center s, center s), ∀ x, Cap x ((g (u.core p.1)).b - (g (u.core p.2)).b) (K * ‖p.1 - p.2‖) :=
  tensor_lip (A:=fun d => (g (u.core d)).b) (joint_b u)


theorem P_lip (u : Atlas s c) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ p in 𝓝 (center s, center s), ∀ x, Cap x (u.P p.1 - u.P p.2) (K * ‖p.1 - p.2‖) :=
  tensor_lip (A:=fun d => u.P d) (joint_P u)

theorem P_grad_small (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x i j k, |eval x (chart.d k (u.P d i j))| ≤ ε := by
  refine tensor_grad_small (A:=fun d => u.P d) (joint_P u) ?_ he
  intro i j k
  dsimp only
  rw [P_center]
  simp

theorem P_small (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x, Cap x (u.P d) ε :=
  tensor_small (A:=u.P) (joint_P u) (P_center u) he

theorem q_small (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), ∀ x, Cap x ((g (u.core d)).q - delta) ε := by
  have h i j : JointAt (center s) (fun _ => (delta : Tensor R) i j) := by
    unfold delta
    split
    · exact JointAt.one
    · exact JointAt.zero
  exact tensor_small (A:=fun d => (g (u.core d)).q - delta)
    (fun i j => (joint_q u i j).sub (h i j)) (by dsimp only; rw [q_center,sub_self]) he

theorem v_lip (u : Atlas s c) : FieldLip s (fun d => (g (u.core d)).v) := field_lip (joint_v u)
theorem w_lip (u : Atlas s c) : FieldLip s (fun d => (g (u.core d)).w) := field_lip (joint_w u)

#print axioms field_small
#print axioms tensor_lip
#print axioms tensor_small
#print axioms tensor_grad_small
#print axioms q_lip
#print axioms q_grad_small
#print axioms b_lip
#print axioms P_lip
#print axioms P_grad_small
#print axioms P_small
#print axioms q_small
#print axioms v_lip
#print axioms w_lip

end ADM.Quantum.Motion
