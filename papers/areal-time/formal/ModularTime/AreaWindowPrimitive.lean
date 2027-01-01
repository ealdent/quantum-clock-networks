import ModularTime.AreaClockAverage

/-! Product rule for indefinite Lebesgue integrals. The two factors
need only be primitives of integrable functions, so the point bound
can be used on absolutely continuous paths without differentiating a
singular cotangent at the edge of the support. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter
open scoped Interval
set_option maxHeartbeats 1650000

variable {f g F G : ℝ → ℝ} {T : ℝ}

def Primitive (T : ℝ) (F f : ℝ → ℝ) :=
  IntegrableOn f (Ioc 0 T) ∧
  ∀ x ∈ Icc 0 T, (∫ s in Ioc 0 x, f s) = F x - F 0

theorem of_derivative (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ x ∈ Icc 0 T, HasDerivAt F (f x) x) : Primitive T F f := by
  refine ⟨hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  intro x hx
  have h : [[(0:ℝ),x]] ⊆ Icc 0 T := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc le_rfl hx.2
  rw [← intervalIntegral.integral_of_le hx.1]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd y (h hy))
    ((hf.mono h).intervalIntegrable)

theorem Primitive.sub (h : Primitive T F f) {x : ℝ} (hx : x ∈ Icc 0 T) :
    Primitive x F f := ⟨h.1.mono_set (Ioc_subset_Ioc le_rfl hx.2),
      fun y hy => h.2 y ⟨hy.1,hy.2.trans hx.2⟩⟩

theorem Primitive.continuous (ht : 0 ≤ T) (h : Primitive T F f) :
    ContinuousOn F (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr h.1)
    (left_mem_uIcc (α:=ℝ))
  rw [uIcc_of_le ht] at hc
  apply (hc.add (continuousOn_const (c:=F 0))).congr
  intro y hy
  simp only [intervalIntegral.integral_of_le hy.1,h.2 y hy,sub_add_cancel]

private theorem triangle (ht : 0 ≤ T) (hF : Primitive T F f) (hG : Primitive T G g) :
    (∫ x in Ioc 0 T, f x*(G x-G 0)) =
    (∫ y in Ioc 0 T, (F T-F y)*g y) := by
  let μ := volume.restrict (Ioc 0 T)
  let A := {z : ℝ × ℝ | z.2 ≤ z.1}
  let r (x y : ℝ) := if y ≤ x then f x*g y else 0
  have ha : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
  have hi : Integrable (Function.uncurry r) (μ.prod μ) := by
    convert (Integrable.mul_prod hF.1 hG.1).indicator ha using 1
  have hl (x : ℝ) (hx : x ∈ Ioc 0 T) : ∫ y, r x y ∂μ = f x*(G x-G 0) := by
    have he : r x = (Iic x).indicator (fun y => f x*g y) := by
      ext y
      simp only [r,indicator,mem_Iic]
    rw [he,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,
      inf_eq_right.mpr hx.2,integral_const_mul,hG.2 _ (Ioc_subset_Icc_self hx)]
  have hr (y : ℝ) (hy : y ∈ Ioc 0 T) : ∫ x, r x y ∂μ = (F T-F y)*g y := by
    have he : (fun x => r x y) = (Ici y).indicator (fun x => f x*g y) := by
      ext x
      simp only [r,indicator,mem_Ici]
    rw [he,integral_indicator measurableSet_Ici,integral_mul_const,integral_Ici_eq_integral_Ioi,
      ← compl_Iic,setIntegral_compl measurableSet_Iic hF.1]
    rw [Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      inf_eq_right.mpr hy.2,hF.2 _ (Ioc_subset_Icc_self hy),hF.2 T (right_mem_Icc.mpr ht)]
    ring
  exact (integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono
    (fun x hx => (hl x hx).symm))).trans ((integral_integral_swap hi).trans
      (integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hr)))

theorem Primitive.product (ht : 0 ≤ T) (hF : Primitive T F f) (hG : Primitive T G g) :
    Primitive T (fun x => F x*G x) (fun x => f x*G x+F x*g x) := by
  have h1 := hF.1.mul_continuousOn_of_subset (hG.continuous ht) measurableSet_Ioc
    isCompact_Icc Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun x => F x*g x) (Ioc 0 T) := by
    simpa only [mul_comm] using hG.1.mul_continuousOn_of_subset
      (hF.continuous ht) measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  refine ⟨h1.add h2,?_⟩
  intro x hx
  have hsub : Ioc 0 x ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl hx.2
  have hi := h1.mono_set hsub
  have hj := h2.mono_set hsub
  have he := triangle hx.1 (hF.sub hx) (hG.sub hx)
  simp only [mul_sub,sub_mul] at he
  rw [integral_sub hi ((hF.sub hx).1.mul_const _),integral_sub
    ((hG.sub hx).1.const_mul _) hj,integral_const_mul,integral_mul_const,
    hF.2 _ hx,hG.2 _ hx] at he
  rw [integral_add hi hj]
  linarith only [he]

theorem Primitive.square (ht : 0 ≤ T) (h : Primitive T F f) :
    Primitive T (fun x => F x^2) (fun x => 2*F x*f x) := by
  convert h.product ht h using 1
  · ext x; ring
  · ext x; ring

end ModularTime.Gowdy.Window
