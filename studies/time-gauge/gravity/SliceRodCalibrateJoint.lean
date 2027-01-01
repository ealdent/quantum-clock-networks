import SliceRodCalibratePower
import SliceMeshGrid

/-! # A finite joint physical measurement by binning one anti-Wick label -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball weaken)
open TorusAtlas.Clip (Labels Window)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector Propagates packetState UniformZero)
open Osgood.Pair
open Motion.Moving (gain gain_pos gain_cap Segment Corresponds Speed LocalBounds)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
variable {us : Atlas s (-4*H)}

namespace Joint

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open AntiWick.Infinite (End physical physical_selfAdjoint operator_inner weak_integrable
  operator_positive analyze law diagonal diagonal_integrable resolution)
open Motion.Moving (observable)

variable {δ : ℝ} (g : Mesh.Grid 1 δ) (A B : Detector)

abbrev Index (g : Mesh.Grid 1 δ) := Fin (g.n * g.n)

def tag (z : Labels) : Index g := finProdFinEquiv (g.cell (A.value z),g.cell (B.value z))

def raw (i : Index g) : ℝ × ℝ :=
  (g.value (finProdFinEquiv.symm i).1, g.value (finProdFinEquiv.symm i).2)

theorem tag_error (hA : A.cap ≤ 1) (hB : B.cap ≤ 1) (z : Labels) :
    dist (raw g (tag g A B z)) (A.value z,B.value z) ≤ δ := by
  simp only [raw,tag,Equiv.symm_apply_apply,Prod.dist_eq,Real.dist_eq]
  exact max_le (g.error _ ((A.bounded _).trans hA)) (g.error _ ((B.bounded _).trans hB))

theorem tag_measurable : Measurable (tag g A B) :=
  (measurable_of_finite finProdFinEquiv).comp
    ((g.measurable.comp A.measurable).prodMk (g.measurable.comp B.measurable))

def bin (i : Index g) : Detector where
  value z := if tag g A B z = i then 1 else 0
  measurable := Measurable.ite ((tag_measurable g A B) (measurableSet_singleton i))
    measurable_const measurable_const
  cap := 1
  bounded _ := by split <;> simp
  invariant j t z := by simp only [tag,A.invariant j t z,B.invariant j t z]

def meter (h : ℝ) (i : Index g) : End := observable (bin g A B i) h

theorem povm (h : ℝ) : Sample.IsPOVM (meter g A B h) := by
  refine ⟨fun _ => Motion.Moving.selfAdjoint _ _,?_,?_⟩
  · intro i x
    let D := (bin g A B i).dilate (Real.sqrt h)
    exact operator_positive D.value D.measurable D.bounded
      (fun z => by change 0 ≤ if tag g A B (Real.sqrt h • z) = i then (1:ℝ) else 0
                   split <;> norm_num) x.val
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let D := fun i => (bin g A B i).dilate (Real.sqrt h)
  have he (i : Index g) : ⟪x,meter g A B h i y⟫_ℂ =
      ∫ z, conj (analyze AllMode x.val z) * ((D i).value z : ℂ) * analyze AllMode y.val z
        ∂law AllMode :=
    operator_inner (D i).value (D i).measurable (D i).bounded _ _
  rw [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.one_apply]
  simp_rw [he]
  rw [← integral_finset_sum _ (fun i _ =>
    weak_integrable (D i).value (D i).measurable (D i).bounded x.val y.val)]
  change _ = ⟪x.val,y.val⟫_ℂ
  rw [← resolution]
  apply integral_congr_ae
  filter_upwards with z
  have hval (i : Index g) :
      (D i).value z = if tag g A B (Real.sqrt h • z) = i then 1 else 0 := rfl
  rw [← Finset.sum_mul,← Finset.mul_sum,← Complex.ofReal_sum]
  simp [hval]

/-- The Born sum on any event is the corresponding probability under the
single full-product Husimi law. -/
theorem born (h : ℝ) (x : ↥neutral) (S : Finset (Index g)) :
    (∑ i ∈ S, Sample.ev x (meter g A B h i)) =
      ∫ z, (if tag g A B (Real.sqrt h • z) ∈ S then (1:ℝ) else 0) *
        ‖analyze AllMode x.val z‖^2 ∂law AllMode := by
  let D := fun i => (bin g A B i).dilate (Real.sqrt h)
  have he (i : Index g) : Sample.ev x (meter g A B h i) =
      ∫ z, (D i).value z * ‖analyze AllMode x.val z‖^2 ∂law AllMode :=
    congrArg Complex.re (diagonal (D i).value (D i).measurable (D i).bounded x.val)
  simp_rw [he]
  rw [← integral_finset_sum _ (fun i _ =>
    diagonal_integrable (D i).value (D i).measurable (D i).bounded x.val)]
  apply integral_congr_ae
  filter_upwards with z
  have hval (i : Index g) :
      (D i).value z = if tag g A B (Real.sqrt h • z) = i then 1 else 0 := rfl
  simp only [← Finset.sum_mul,hval,Finset.sum_ite_eq]

#print axioms tag_error
#print axioms povm
#print axioms born
end Joint
end ADM.Slice.Rod.StripeClock
