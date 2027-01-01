import GowdyVolumePropLimit

/-! # Direct integral across both signs of the scale -/
noncomputable section
namespace ADM.Gowdy.VolumeProp
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Model E)

private theorem action_mem (a b : ℝ) (x : Kin E) :
    MemLp (fun k => U A k a b (x k)) 2 (volume : Measure ℝ) :=
  (Lp.memLp x).of_le (fibre_strong A a b (Lp.stronglyMeasurable x)).aestronglyMeasurable
    (ae_of_all _ fun k => ((U A k a b).norm_map _).le)

private def action (a b : ℝ) (x : Kin E) : Kin E := (action_mem A a b x).toLp _

private theorem action_ae (a b : ℝ) (x : Kin E) :
    ⇑(action A a b x) =ᵐ[volume] fun k => U A k a b (x k) :=
  (action_mem A a b x).coeFn_toLp

private theorem action_inv (a b : ℝ) (x : Kin E) : action A b a (action A a b x) = x := by
  apply Lp.ext
  filter_upwards [action_ae A b a (action A a b x),action_ae A a b x] with k h h'
  rw [h,h',comp,self]

def direct (a b : ℝ) : Op (Kin E) where
  toFun := action A a b
  invFun := action A b a
  left_inv := action_inv A a b
  right_inv := action_inv A b a
  map_add' x y := by
    apply Lp.ext
    filter_upwards [action_ae A a b (x+y),action_ae A a b x,action_ae A a b y,
      Lp.coeFn_add x y,Lp.coeFn_add (action A a b x) (action A a b y)] with k hz hx hy h h'
    simp only [hz,h,h',Pi.add_apply,hx,hy,map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [action_ae A a b (c • x),action_ae A a b x,Lp.coeFn_smul c x,
      Lp.coeFn_smul c (action A a b x)] with k hz hx h h'
    simp only [hz,h,h',Pi.smul_apply,hx,map_smul,RingHom.id_apply]
  norm_map' x := by
    change ‖action A a b x‖ = ‖x‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [action_ae A a b x] with k hk
    rw [hk,LinearIsometryEquiv.norm_map]

theorem direct_ae (a b : ℝ) (x : Kin E) :
    ⇑(direct A a b x) =ᵐ[volume] fun k => U A k a b (x k) :=
  action_ae A a b x

theorem direct_strong (x : Kin E) :
    Continuous (fun z : ℝ × ℝ => direct A z.1 z.2 x) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hi : Integrable (fun k => ‖x k‖^2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  refine dominated (X := fun z : ℝ × ℝ => direct A z.1 z.2 x)
    (f := fun z k => U A k z.1 z.2 (x k))
    (fun z => direct_ae A z.1 z.2 x) (direct_ae A t.1 t.2 x)
    (ae_of_all _ fun k => (joint_times A k (x k)).tendsto t) (hi.const_mul 4) ?_
  refine Eventually.of_forall fun z => ae_of_all _ fun k => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  ring

theorem direct_joint :
    Continuous (fun z : ℝ × ℝ × Kin E => direct A z.1 z.2.1 z.2.2) := by
  have hc := ArealSum.joint_of_strong
    (fun z : ℝ × ℝ => (direct A z.1 z.2).toLinearIsometry.toContinuousLinearMap)
    (direct_strong A) (fun z x => ((direct A z.1 z.2).norm_map x).le)
  exact hc.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

def dynamics : Dynamics (Kin E) where
  U := direct A
  self a x := by
    apply Lp.ext
    filter_upwards [direct_ae A a a x] with k h
    rw [h,self]
  comp a b c x := by
    apply Lp.ext
    filter_upwards [direct_ae A b c (direct A a b x),direct_ae A a b x,direct_ae A a c x]
      with k ha hb hc
    rw [ha,hb,hc,comp]
  joint := direct_joint A

theorem dynamics_ae (a b : ℝ) (x : Kin E) :
    ⇑((dynamics A).U a b x) =ᵐ[volume] fun k => U A k a b (x k) :=
  direct_ae A a b x

#print axioms direct
#print axioms direct_ae
#print axioms direct_strong
#print axioms direct_joint
#print axioms dynamics
#print axioms dynamics_ae

end ADM.Gowdy.VolumeProp
