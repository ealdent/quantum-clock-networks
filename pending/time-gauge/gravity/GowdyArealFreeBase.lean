import GowdyHistoryShift
import GowdyWeylAction
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Lifting the remaining Gowdy modes to the homogeneous momentum representation

The fibre may be any complex inner product space. Strong convergence of
unitaries lifts for arbitrary filters, by density of finite simple sections.
-/
noncomputable section
namespace ADM.Gowdy.ArealFree
open History MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def fibreMap (V : Op E) : Kin E →ₗᵢ[ℂ] Kin E where
  __ := V.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 2 volume
  norm_map' x := by
    rw [Lp.norm_def,Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae
    filter_upwards [V.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp x] with p hp
    exact (congrArg norm hp).trans (V.norm_map (x p))

private theorem fibreMap_ae (V : Op E) (x : Kin E) :
    ⇑(fibreMap V x) =ᵐ[volume] fun p => V (x p) :=
  V.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' x

private theorem fibreMap_inv (V : Op E) (x : Kin E) :
    fibreMap V.symm (fibreMap V x) = x := by
  apply Lp.ext
  filter_upwards [fibreMap_ae V.symm (fibreMap V x),fibreMap_ae V x] with p hp h
  rw [hp,h,LinearIsometryEquiv.symm_apply_apply]

/-- Apply the same unitary on all momentum fibres. -/
def lift (V : Op E) : Op (Kin E) where
  __ := fibreMap V
  invFun := fibreMap V.symm
  left_inv := fibreMap_inv V
  right_inv := fibreMap_inv V.symm

theorem lift_ae (V : Op E) (x : Kin E) :
    ⇑(lift V x) =ᵐ[volume] fun p => V (x p) :=
  fibreMap_ae V x

theorem lift_symm (V : Op E) : (lift V).symm = lift V.symm := rfl

theorem lift_id (V : Op E) (h : ∀ v, V v = v) (x : Kin E) : lift V x = x := by
  apply Lp.ext
  filter_upwards [lift_ae V x] with p hp
  rw [hp,h]

theorem lift_comp {V W T : Op E} (h : ∀ v, V (W v) = T v) (x : Kin E) :
    lift V (lift W x) = lift T x := by
  apply Lp.ext
  filter_upwards [lift_ae V (lift W x),lift_ae W x,lift_ae T x] with p hp hq hr
  rw [hp,hq,h,hr]

theorem lift_trans (V W : Op E) : (lift V).trans (lift W) = lift (V.trans W) := by
  ext1 x
  exact lift_comp (V := W) (W := V) (T := V.trans W) (fun _ => rfl) x

theorem shift_lift (a : ℝ) (V : Op E) (x : Kin E) :
    shift a (lift V x) = lift V (shift a x) := by
  apply Lp.ext
  filter_upwards [shift_ae a (lift V x),Weyl.shift_ae a (lift_ae V x),
    lift_ae V (shift a x),shift_ae a x] with p hp hq hr ht
  rw [hp,hq,hr,ht]

theorem lift_indicator (V : Op E) {s : Set ℝ} (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) (v : E) :
    lift V (indicatorConstLp 2 hs hf v) = indicatorConstLp 2 hs hf (V v) := by
  apply Lp.ext
  filter_upwards [lift_ae V (indicatorConstLp 2 hs hf v),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := v),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := V v)] with p hp hq hr
  rw [hp,hq,hr]
  by_cases h : p ∈ s
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,map_zero]

theorem lift_tendsto {ι : Type*} {l : Filter ι} {V : ι → Op E} {W : Op E}
    (h : ∀ v, Tendsto (fun i => V i v) l (𝓝 (W v))) (x : Kin E) :
    Tendsto (fun i => lift (V i) x) l (𝓝 (lift W x)) := by
  have he : UniformEquicontinuous (fun i => ⇑(lift (V i))) :=
    LipschitzWith.uniformEquicontinuous _ 1 fun i => (lift (V i)).isometry.lipschitz
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (fun y : Kin E => Tendsto (fun i => lift (V i) y) l (𝓝 (lift W y))) ?_ ?_
    (he.equicontinuous.isClosed_setOf_tendsto (lift W).continuous) x
  · intro v s hs hf
    simp only [Lp.simpleFunc.coe_indicatorConst,lift_indicator]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [indicatorConstLp_sub,norm_indicatorConstLp (p := 2) (by norm_num) (by norm_num)]
    simpa only [zero_mul] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (h v)).mul_const
        (volume.real s ^ (1 / (2 : ℝ≥0∞).toReal))
  · intro _ _ _ _ _ ha hb
    simpa only [map_add] using ha.add hb

theorem joint_of_strong {ι : Type*} [TopologicalSpace ι] (F : ι → Op E)
    (h : ∀ v, Continuous (fun i => F i v)) :
    Continuous (fun p : ι × E => F p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  have a : Tendsto (fun p : ι × E => p.2) (𝓝 (t, x)) (𝓝 x) := continuous_snd.tendsto _
  have b : Tendsto (fun p : ι × E => F p.1 x) (𝓝 (t, x)) (𝓝 (F t x)) :=
    ((h x).comp continuous_fst).tendsto _
  have c := (tendsto_iff_dist_tendsto_zero.mp a).add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [add_zero] at c
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) c
  exact (dist_triangle (F p.1 p.2) (F p.1 x) (F t x)).trans_eq
    (congrArg (· + dist (F p.1 x) (F t x)) ((F p.1).isometry.dist_eq p.2 x))

theorem lift_joint {ι : Type*} [TopologicalSpace ι] (V : ι → Op E)
    (h : ∀ v, Continuous (fun i => V i v)) :
    Continuous (fun p : ι × Kin E => lift (V p.1) p.2) := by
  apply joint_of_strong (fun i => lift (V i))
  intro x
  exact continuous_iff_continuousAt.mpr fun i => lift_tendsto (fun v => (h v).tendsto i) x

#print axioms lift
#print axioms lift_ae
#print axioms lift_symm
#print axioms lift_id
#print axioms lift_comp
#print axioms lift_trans
#print axioms shift_lift
#print axioms lift_indicator
#print axioms lift_tendsto
#print axioms joint_of_strong
#print axioms lift_joint

end ADM.Gowdy.ArealFree
