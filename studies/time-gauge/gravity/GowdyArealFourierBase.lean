import GowdyArealFree
import GowdyWeylFourier

/-! # Elementary sections in the homogeneous momentum representation

Any Hilbert-valued section can be approximated by sums of scalar
wavefunctions times constant vectors. Indicator functions suffice.
-/
noncomputable section
namespace ADM.Gowdy.ArealFourier
open History MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A scalar wavefunction times a fixed vector of the remaining modes. -/
def tensor (f : Weyl.H) (v : E) : Kin E :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).compLp f

theorem tensor_ae (f : Weyl.H) (v : E) :
    ⇑(tensor f v) =ᵐ[volume] fun p => f p • v :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).coeFn_compLp' f

theorem tensor_inner (f g : Weyl.H) (v w : E) :
    ⟪tensor f v,tensor g w⟫_ℂ = ⟪f,g⟫_ℂ * ⟪v,w⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [tensor_ae f v,tensor_ae g w] with p hp hq
  rw [hp,hq,inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

theorem tensor_norm (f : Weyl.H) (v : E) : ‖tensor f v‖ = ‖f‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖f‖ * ‖v‖)).mp
  rw [mul_pow]
  have h := tensor_inner f f v v
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem tensor_sub (f g : Weyl.H) (v : E) :
    tensor (f-g) v = tensor f v - tensor g v := by
  apply Lp.ext
  filter_upwards [tensor_ae (f-g) v,Lp.coeFn_sub f g,Lp.coeFn_sub (tensor f v) (tensor g v),
    tensor_ae f v,tensor_ae g v] with p hp hq hr hs ht
  rw [hp,hq,Pi.sub_apply,hr,Pi.sub_apply,hs,ht,sub_smul]

theorem tensor_continuous (v : E) : Continuous (fun f : Weyl.H => tensor f v) :=
  (((ContinuousLinearMap.id ℂ ℂ).smulRight v).compLpL 2 volume).continuous

theorem tensor_indicator {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (v : E) :
    tensor (indicatorConstLp 2 hs hf (1:ℂ)) v = indicatorConstLp 2 hs hf v := by
  apply Lp.ext
  filter_upwards [tensor_ae (indicatorConstLp 2 hs hf (1:ℂ)) v,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := (1:ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := v)] with p hp hq hr
  rw [hp,hq,hr]
  by_cases h : p ∈ s
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,one_smul]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_smul]

theorem tensor_induction (P : Kin E → Prop) (hc : IsClosed {x | P x})
    (ha : ∀ x y, P x → P y → P (x+y)) (h : ∀ f v, P (tensor f v)) (x : Kin E) :
    P x := by
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) P ?_ ?_ hc x
  · intro v s hs hf
    rw [Lp.simpleFunc.coe_indicatorConst,← tensor_indicator]
    exact h _ _
  · intro _ _ _ _ _ h₁ h₂
    exact ha _ _ h₁ h₂

theorem tensor_ext {A B : Op (Kin E)} (h : ∀ f v, A (tensor f v) = B (tensor f v)) :
    A = B := by
  ext1 x
  refine tensor_induction (fun y => A y = B y) (isClosed_eq A.continuous B.continuous)
    ?_ h x
  intro y z hy hz
  rw [map_add,map_add,hy,hz]

theorem lift_tensor (V : Op E) (f : Weyl.H) (v : E) :
    ArealFree.lift V (tensor f v) = tensor f (V v) := by
  apply Lp.ext
  filter_upwards [ArealFree.lift_ae V (tensor f v),tensor_ae f v,tensor_ae f (V v)]
    with p hp hq hr
  rw [hp,hq,hr,map_smul]

theorem W_tensor (a b : ℝ) (f : Weyl.H) (v : E) :
    ArealFree.W a b (tensor f v) = tensor (Weyl.W a b f) v := by
  apply Lp.ext
  filter_upwards [ArealFree.W_ae a b (tensor f v),Weyl.shift_ae a (tensor_ae f v),
    tensor_ae (Weyl.W a b f) v,Weyl.W_ae a b f] with p hp hq hr hs
  rw [hp,hq,hr,hs,smul_smul]
  rfl

#print axioms tensor
#print axioms tensor_ae
#print axioms tensor_inner
#print axioms tensor_norm
#print axioms tensor_sub
#print axioms tensor_continuous
#print axioms tensor_indicator
#print axioms tensor_induction
#print axioms tensor_ext
#print axioms lift_tensor
#print axioms W_tensor

end ADM.Gowdy.ArealFourier
