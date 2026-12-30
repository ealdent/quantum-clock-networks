import TorusMovingCurvTaylor

/-! # Uniform estimates on the first jets of the metric and the lapse

The atlas norm controls base-point motion uniformly over the spatial
cell. The displacement will only enter quadratically in the weaker H¹
norm after integration.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Curv
open TorusSpace Wheeler Filter
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball Gauge frame)
open EinsteinVertex (gradient raised)
open Taylor (point)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas.Local (JointAt)
variable {s c : ℝ} {u : Atlas s c} {d z : Input}

private def Uniform {E : Type} [NormedAddCommGroup E] (s : ℝ) (B : Input → Point → E) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (center s,center s), ∀ x,
    ‖B p.1 x - B p.2 x‖ ≤ C * ‖p.1-p.2‖

private theorem uniform_scalar {f : Input → R} (h : JointAt (center s) f) :
    Uniform s (fun y x => eval x (f y)) := by
  simpa only [Uniform,FieldLip,Real.norm_eq_abs,map_sub] using field_lip h

private theorem uniform_pi {E : Type} [NormedAddCommGroup E] {B : Input → Point → I → E}
    (h : ∀ i, Uniform s (fun y x => B y x i)) : Uniform s B := by
  unfold Uniform at h
  choose C hC h' using h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨C i,hC i,?_⟩
  filter_upwards [eventually_all.mpr h'] with p hp x
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (hC i).le (norm_nonneg _))).mpr fun j => ?_
  exact (hp j x).trans (mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ _)) (norm_nonneg _))

private theorem uniform_prod {E W : Type} [NormedAddCommGroup E] [NormedAddCommGroup W]
    {B : Input → Point → E × W} (h : Uniform s (fun y x => (B y x).1))
    (k : Uniform s (fun y x => (B y x).2)) : Uniform s B := by
  obtain ⟨C,hC,h'⟩ := h
  obtain ⟨D,_,k'⟩ := k
  refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
  filter_upwards [h',k'] with p hp kp x
  rw [Prod.norm_def]
  exact max_le
    ((hp x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((kp x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

def jet (b : Gauge u) (z : Input) (x : Point) : Block := data (u.core z) (m b z) x

theorem jet_lip (b : Gauge u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (center s,center s), ∀ x,
      ‖jet b p.1 x - jet b p.2 x‖ ≤ C * ‖p.1-p.2‖ := by
  change Uniform s (jet b)
  have hm := m_joint b (center_ball u)
  refine uniform_prod (uniform_pi fun i => uniform_pi fun j => ?_)
    (uniform_prod (uniform_pi fun k => uniform_pi fun i => uniform_pi fun j => ?_)
      (uniform_prod ?_ (uniform_pi fun k => ?_)))
  · exact uniform_scalar (joint_q u i j)
  · exact uniform_scalar ((joint_q u i j).d k)
  · exact uniform_scalar hm
  · exact uniform_scalar (hm.d k)

theorem jet_center (b : Gauge u) (x : Point) : jet b (center s) x = origin := by
  have hq : point x (g (u.core (center s))).q = delta :=
    congrArg Prod.fst (Taylor.data_center u x)
  have hg (k : I) : dT chart k (g (u.core (center s))).q = 0 := by
    rw [q_center,dT_delta]
  simp only [jet,data,hq,hg,m_center,map_one,Derivation.map_one_eq_zero,map_zero]
  rfl

theorem base_dist (b : Gauge u) (z : Input) (x : Point) :
    ‖base (u.core z) x - origin‖ ≤ ‖jet b z x - origin‖ ∧
    ‖jet b z x - base (u.core z) x‖ ≤ ‖jet b z x - origin‖ := by
  have h₁ := norm_fst_le (jet b z x - origin)
  have h₂ := norm_snd_le (jet b z x - origin)
  constructor
  · rw [Prod.norm_def]
    exact max_le h₁ (by
      change ‖((0,1,0) - (0,1,0) : Connection ℝ × ℝ × Vec ℝ)‖ ≤ _
      rw [sub_self,norm_zero]
      exact norm_nonneg _)
  · rw [Prod.norm_def]
    exact max_le (by
      change ‖(jet b z x).1 - (jet b z x).1‖ ≤ _
      rw [sub_self,norm_zero]
      exact norm_nonneg _) h₂

theorem step_le (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) (x : Point) :
    ‖step (X d z) x‖ ≤ ‖jet b d x - jet b z x‖ := by
  rw [jet,jet,data_add hd hz]
  simp only [data,step,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,add_sub_cancel_left,
    Prod.norm_def,norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max (norm_nonneg _) (norm_nonneg _)))

theorem jet_small (b : Gauge u) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (center s,center s), ∀ x, ‖jet b p.1 x - jet b p.2 x‖ < r := by
  obtain ⟨C,_,hC⟩ := jet_lip b
  have ht : Tendsto (fun p : Input × Input => C * ‖p.1-p.2‖) (𝓝 (center s,center s)) (𝓝 0) := by
    simpa using (show Continuous (fun p : Input × Input => C * ‖p.1-p.2‖) by
      fun_prop).tendsto (center s,center s)
  filter_upwards [hC,ht.eventually (gt_mem_nhds hr)] with p hp ht' x
  exact (hp x).trans_lt ht'

theorem jet_near (b : Gauge u) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 (center s), ∀ x, ‖jet b z x - origin‖ < r := by
  have ht : Tendsto (fun z : Input => (z,center s)) (𝓝 (center s)) (𝓝 (center s,center s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (jet_small b hr)] with z hz x
  rw [← jet_center b x]
  exact hz x

theorem step_small (b : Gauge u) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (center s,center s), ∀ x, ‖step (X p.1 p.2) x‖ < r := by
  filter_upwards [jet_small b hr,continuousAt_fst.eventually u.near,
    continuousAt_snd.eventually u.near] with p hp hd hz x
  exact (step_le b hd hz x).trans_lt (hp x)

#print axioms jet_lip
#print axioms jet_center
#print axioms base_dist
#print axioms step_le
#print axioms jet_small
#print axioms jet_near
#print axioms step_small
end ADM.Quantum.Motion.Moving.Curv
