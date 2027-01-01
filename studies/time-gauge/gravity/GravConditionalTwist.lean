import GravConditionalState

/-! # Preparing the histories by a controlled gravitational phase -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open HalfFock.Dilation (evolution evolution_ae)

theorem rotate_joint : Continuous (fun p : Weighted × ℝ => rotate p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine ((rotate_continuous p.1).comp continuous_snd |>.tendsto p).congr_dist ?_
  simp only [Function.comp_apply,Isometry.dist_eq (LinearIsometryEquiv.isometry _)]
  simpa only [dist_self] using
    ((continuous_const (y:=p.1)).dist continuous_fst).tendsto p

private theorem twist_mem (k : ℝ) (v : Space) :
    MemLp (fun t => rotate (k*clock t) (v t)) 2 μ :=
  (Lp.memLp v).of_le (rotate_joint.comp_stronglyMeasurable
    ((Lp.stronglyMeasurable v).prodMk
      (((measurable_const (a:=k)).mul clock_measurable).stronglyMeasurable))).aestronglyMeasurable
    (ae_of_all _ fun t => ((rotate (k*clock t)).norm_map _).le)

private def raw (k : ℝ) (v : Space) : Space := (twist_mem k v).toLp _

private theorem raw_ae (k : ℝ) (v : Space) :
    ⇑(raw k v) =ᵐ[μ] fun t => rotate (k*clock t) (v t) := (twist_mem k v).coeFn_toLp

private theorem raw_add (k l : ℝ) (v : Space) : raw k (raw l v) = raw (k+l) v := by
  apply Lp.ext
  filter_upwards [raw_ae k (raw l v),raw_ae l v,raw_ae (k+l) v] with t h a b
  rw [h,a,b,rotate_add,add_mul]

private theorem raw_zero (v : Space) : raw 0 v = v := by
  apply Lp.ext
  filter_upwards [raw_ae 0 v] with t h
  rw [h,zero_mul,rotate_zero]

def twist (k : ℝ) : Space ≃ₗᵢ[ℂ] Space where
  toFun := raw k
  invFun := raw (-k)
  left_inv v := by rw [raw_add,neg_add_cancel,raw_zero]
  right_inv v := by rw [raw_add,add_neg_cancel,raw_zero]
  norm_map' v := by
    change ‖raw k v‖ = ‖v‖
    apply Rate.norm_eq_of_norm
    filter_upwards [raw_ae k v] with t h
    rw [h,LinearIsometryEquiv.norm_map]
  map_add' v w := by
    apply Lp.ext
    filter_upwards [raw_ae k (v+w),Lp.coeFn_add v w,Lp.coeFn_add (raw k v) (raw k w),
      raw_ae k v,raw_ae k w] with t h e p a b
    simp only [h,e,p,a,b,Pi.add_apply,map_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [raw_ae k (c • v),Lp.coeFn_smul c v,Lp.coeFn_smul c (raw k v),
      raw_ae k v] with t h e p a
    simp only [h,e,p,a,Pi.smul_apply,map_smul,RingHom.id_apply]

theorem twist_ae (k : ℝ) (v : Space) :
    ⇑(twist k v) =ᵐ[μ] fun t => rotate (k*clock t) (v t) := raw_ae _ _

theorem twist_add (k l : ℝ) (v : Space) : twist k (twist l v) = twist (k+l) v := raw_add _ _ _

theorem twist_state (k : ℝ) : twist k (J 1) = state k := by
  apply Lp.ext
  filter_upwards [twist_ae k (J 1),J_ae 1,state_ae k] with t a b d
  rw [a,b,d,map_one (slice t),ray]

/-- How the metric dilation acts on the prepared vector before any
conditioning. The twist is fixed while the two factors evolve. -/
theorem evolve_state (k s : ℝ) :
    Rate.evolve s (state k) =
      twist k (tensor (evolution ((3/2)*s) (WJ 1)) (ray (k*s))) := by
  apply Lp.ext
  let a := (3/2:ℝ)*s
  filter_upwards [dilation k s,twist_ae k (tensor (evolution a (WJ 1)) (ray (k*s))),
    tensor_ae (evolution a (WJ 1)) (ray (k*s)),evolution_ae a (WJ 1),
    Rate.scaled_ae a (WJ_ae 1),state_ae k] with t h e b c d g
  rw [h,e,b,c,d,g,eval_one,mul_one,map_smul,rotate_ray,rotate_ray,add_comm]

#print axioms twist
#print axioms twist_ae
#print axioms twist_state
#print axioms evolve_state
end ADM.Quantum.GravJoint.Conditional
