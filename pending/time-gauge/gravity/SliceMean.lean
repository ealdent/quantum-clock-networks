import SliceMeanBase
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Bochner averages of operator-valued metric readings with moving scalar weights -/
noncomputable section
namespace ADM.Slice

open Filter MeasureTheory
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {ι : Type*}
variable {R D : ι → ℝ → X → A} {w v dw : ι → ℝ → X → ℝ} {t : ℝ}

section Integral

variable [CompleteSpace A] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

theorem commute_integral {F : α → A} {b : A} (hf : Integrable F μ)
    (h : ∀ᵐ x ∂μ, Commute (F x) b) : Commute (∫ x, F x ∂μ) b := by
  let L := ContinuousLinearMap.mul ℝ A
  change L.flip b (∫ x, F x ∂μ) = L b (∫ x, F x ∂μ)
  rw [← (L.flip b).integral_comp_comm hf, ← (L b).integral_comp_comm hf]
  exact integral_congr_ae (h.mono fun _ hx => hx.eq)

/-- The two measures need not coincide or be probability measures. No use of Fubini. -/
theorem commute_integrals {F : α → A} {G : β → A} (hf : Integrable F μ) (hg : Integrable G ν)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Commute (F x) (G y)) :
    Commute (∫ x, F x ∂μ) (∫ y, G y ∂ν) :=
  commute_integral hf (h.mono fun _ hx =>
    (commute_integral hg (hx.mono fun _ hy => hy.symm)).symm)

end Integral

def weightedRead (I : Finset ι) (R : ι → ℝ → X → A) (w : ι → ℝ → X → ℝ)
    (t : ℝ) (x : X) : A :=
  ∑ i ∈ I, w i t x • R i t x

/-- Both the component and the scalar smearing may depend on time. -/
def weightedRate (I : Finset ι) (R D : ι → ℝ → X → A) (w dw : ι → ℝ → X → ℝ)
    (t : ℝ) (x : X) : A :=
  ∑ i ∈ I, (w i t x • D i t x + dw i t x • R i t x)

theorem weightedRead_deriv (I : Finset ι) (x : X)
    (hd : ∀ i, HasDerivAt (fun s => R i s x) (D i t x) t)
    (hw : ∀ i, HasDerivAt (fun s => w i s x) (dw i t x) t) :
    HasDerivAt (fun s => weightedRead I R w s x) (weightedRate I R D w dw t x) t :=
  HasDerivAt.fun_sum fun i _ => (hw i).fun_smul (hd i)

theorem DenseReads.weighted (h : DenseReads R t) (hc : ∀ i, Continuous (R i t))
    (hd : ∀ i x, HasDerivAt (fun s => R i s x) (D i t x) t)
    (I J : Finset ι) (v w dw : ι → ℝ → X → ℝ) (x y : X) :
    Commute (weightedRead I R v t x) (weightedRate J R D w dw t y) := by
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact (((h.velocity hc hd i j x y).smul_right (w j t y)).add_right
    ((h.value hc i j x y).smul_right (dw j t y))).smul_left (v i t x)

variable {μ ν : Measure X} {I J : Finset ι}

def weightedMean (μ : Measure X) (I : Finset ι) (R : ι → ℝ → X → A)
    (w : ι → ℝ → X → ℝ) (t : ℝ) : A :=
  ∫ x, weightedRead I R w t x ∂μ

variable [CompleteSpace A]

/-- Includes different component selections, smearings and measures on the two sides. -/
theorem DenseReads.mean_commute (h : DenseReads R t) (hc : ∀ i, Continuous (R i t))
    (hd : ∀ i x, HasDerivAt (fun s => R i s x) (D i t x) t)
    (hv : Integrable (weightedRead I R v t) μ)
    (hu : Integrable (weightedRate J R D w dw t) ν) :
    Commute (weightedMean μ I R v t) (∫ y, weightedRate J R D w dw t y ∂ν) :=
  commute_integrals hv hu (Eventually.of_forall fun x =>
    Eventually.of_forall fun y => h.weighted hc hd I J v w dw x y)

/-- A locally dominated derivative gives the actual rate of the Bochner mean and
commutation with that rate. The commutation windows in DenseReads are still pointwise. -/
theorem DenseReads.mean_deriv (h : DenseReads R t) (hc : ∀ i, Continuous (R i t))
    {ε : ℝ} (he : 0 < ε)
    (hd : ∀ s ∈ Metric.ball t ε, ∀ i x, HasDerivAt (fun r => R i r x) (D i s x) s)
    (hw : ∀ s ∈ Metric.ball t ε, ∀ i x, HasDerivAt (fun r => w i r x) (dw i s x) s)
    (hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (weightedRead I R w s) μ)
    (hi : Integrable (weightedRead I R w t) μ)
    (hm' : AEStronglyMeasurable (weightedRate I R D w dw t) μ)
    {B : X → ℝ} (hb : Integrable B μ)
    (hdom : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t ε, ‖weightedRate I R D w dw s x‖ ≤ B x) :
    HasDerivAt (weightedMean μ I R w) (∫ x, weightedRate I R D w dw t x ∂μ) t ∧
      Commute (weightedMean μ I R w t) (deriv (weightedMean μ I R w) t) := by
  obtain ⟨hi', hmean⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weightedRead I R w) (F' := weightedRate I R D w dw) he hm hi hm' hdom hb
    (Eventually.of_forall fun x s hs => weightedRead_deriv I x
      (fun i => hd s hs i x) (fun i => hw s hs i x))
  refine ⟨hmean, ?_⟩
  rw [show deriv (weightedMean μ I R w) t = _ from hmean.deriv]
  exact h.mean_commute hc (hd t (Metric.mem_ball_self he)) hi hi'

#print axioms DenseReads.mean_deriv
#print axioms commute_integrals
#print axioms weightedRead_deriv
#print axioms DenseReads.mean_commute

end ADM.Slice
