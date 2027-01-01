import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integration of two primitives on a triangle

Fubini applies to the inner product of two integrable vector fields on
a bounded square. Slicing the triangle in the two directions gives the
cross term in the product rule. All integrals here are Bochner integrals.
-/
noncomputable section
namespace ADM.Gowdy.VolumePrimitive
open Filter Set MeasureTheory
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {u v h w : ℝ → E} {a b : ℝ}

theorem inner_integral_left {S : Set ℝ} (hh : IntegrableOn h S) (y : E) :
    (∫ s in S, ⟪h s,y⟫_ℂ) = ⟪∫ s in S, h s,y⟫_ℂ := by
  have he := congrArg conj (integral_inner (𝕜 := ℂ) hh y)
  rw [← integral_conj] at he
  simpa only [inner_conj_symm] using he

private def kernel (h w : ℝ → E) (s t : ℝ) : ℂ :=
  if s ≤ t then ⟪h s,w t⟫_ℂ else 0

omit [CompleteSpace E] in
private theorem kernel_mem (hh : IntegrableOn h (Ioc a b)) (hw : IntegrableOn w (Ioc a b)) :
    Integrable (Function.uncurry (kernel h w))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
  have hi := Integrable.op_fst_snd (op := fun p q : E => ⟪p,q⟫_ℂ)
    (continuous_fst.inner continuous_snd)
    ⟨1,fun p q => by rw [one_mul]; exact norm_inner_le_norm p q⟩ hh hw
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  have he : Function.uncurry (kernel h w) = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator
      (fun p => ⟪h p.1,w p.2⟫_ℂ) := by
    ext1 p
    simp only [Function.uncurry,kernel,indicator,mem_setOf_eq]
  rw [he]
  exact hi.indicator hm

private theorem column (hh : IntegrableOn h (Ioc a b)) {t : ℝ} (ht : t ∈ Ioc a b) :
    (∫ s in Ioc a b, kernel h w s t) = ⟪∫ s in Ioc a t, h s,w t⟫_ℂ := by
  have he : (fun s => kernel h w s t) = (Iic t).indicator (fun s => ⟪h s,w t⟫_ℂ) := by
    ext1 s
    simp only [kernel,indicator,mem_Iic]
  rw [he,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,inf_eq_right.mpr ht.2]
  exact inner_integral_left (hh.mono_set (Ioc_subset_Ioc_right ht.2)) (w t)

private theorem row (hw : IntegrableOn w (Ioc a b)) {s : ℝ} (hs : s ∈ Ioc a b) :
    (∫ t in Ioc a b, kernel h w s t) = ⟪h s,∫ t in Ioc s b, w t⟫_ℂ := by
  have he : (fun t => kernel h w s t) = (Ici s).indicator (fun t => ⟪h s,w t⟫_ℂ) := by
    ext1 t
    simp only [kernel,indicator,mem_Ici]
  have hi : Ioc a b ∩ Ici s = Icc s b := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans_le h.1,h.2⟩,h.1⟩⟩
  rw [he,setIntegral_indicator measurableSet_Ici,hi,integral_Icc_eq_integral_Ioc]
  exact integral_inner (hw.mono_set (Ioc_subset_Ioc_left hs.1.le)) (h s)

/-- The triangle identity includes integrability of each iterated integral. -/
theorem triangle (hh : IntegrableOn h (Ioc a b)) (hw : IntegrableOn w (Ioc a b)) :
    IntegrableOn (fun s => ⟪h s,∫ t in Ioc s b, w t⟫_ℂ) (Ioc a b) ∧
    IntegrableOn (fun t => ⟪∫ s in Ioc a t, h s,w t⟫_ℂ) (Ioc a b) ∧
    (∫ s in Ioc a b, ⟪h s,∫ t in Ioc s b, w t⟫_ℂ) =
      ∫ t in Ioc a b, ⟪∫ s in Ioc a t, h s,w t⟫_ℂ := by
  have hi := kernel_mem hh hw
  have hl : EqOn (fun s => ∫ t in Ioc a b, kernel h w s t)
      (fun s => ⟪h s,∫ t in Ioc s b, w t⟫_ℂ) (Ioc a b) := fun _ hs => row hw hs
  have hr : EqOn (fun t => ∫ s in Ioc a b, kernel h w s t)
      (fun t => ⟪∫ s in Ioc a t, h s,w t⟫_ℂ) (Ioc a b) := fun _ ht => column hh ht
  refine ⟨IntegrableOn.congr_fun hi.integral_prod_left hl measurableSet_Ioc,
    IntegrableOn.congr_fun hi.integral_prod_right hr measurableSet_Ioc,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hl,← setIntegral_congr_fun measurableSet_Ioc hr]
  exact integral_integral_swap hi

#print axioms inner_integral_left
#print axioms triangle

end ADM.Gowdy.VolumePrimitive
