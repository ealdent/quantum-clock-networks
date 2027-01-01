import SliceRodCalibrateUniform

/-! # The two marginal first moments approximate the physical operators in norm -/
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
open AntiWick.Infinite (End physical_distance operator_inner weak_integrable analyze law)
open Motion.Moving (observable)

variable {δ : ℝ} (g : Mesh.Grid 1 δ) (A B : Detector)

def moment (h : ℝ) (f : Index g → ℝ) : End :=
  ∑ i, (f i : ℂ) • meter g A B h i

private def binned (f : Index g → ℝ) (hf : ∀ i, |f i| ≤ 1) : Detector where
  value z := f (tag g A B z)
  measurable := (measurable_of_finite f).comp (tag_measurable g A B)
  cap := 1
  bounded _ := hf _
  invariant j t z := by simp only [tag,A.invariant j t z,B.invariant j t z]

private theorem moment_eq (h : ℝ) (f : Index g → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    moment g A B h f = observable (binned g A B f hf) h := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let D := fun i => (bin g A B i).dilate (Real.sqrt h)
  let G := (binned g A B f hf).dilate (Real.sqrt h)
  have he (i : Index g) : ⟪x,meter g A B h i y⟫_ℂ =
      ∫ z, conj (analyze AllMode x.val z) * ((D i).value z : ℂ) * analyze AllMode y.val z
        ∂law AllMode :=
    operator_inner (D i).value (D i).measurable (D i).bounded _ _
  have hh : ⟪x,observable (binned g A B f hf) h y⟫_ℂ =
      ∫ z, conj (analyze AllMode x.val z) * (G.value z : ℂ) * analyze AllMode y.val z
        ∂law AllMode :=
    operator_inner G.value G.measurable G.bounded _ _
  rw [moment,ContinuousLinearMap.sum_apply,inner_sum,hh]
  simp_rw [ContinuousLinearMap.smul_apply,inner_smul_right,he,← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ =>
    (weak_integrable (D i).value (D i).measurable (D i).bounded x.val y.val).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  let j := tag g A B (Real.sqrt h • z)
  have hval (i : Index g) : (D i).value z = if j = i then 1 else 0 := rfl
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [hval,if_pos rfl,Complex.ofReal_one,show G.value z = f j from rfl]
    ring
  · intro i _ hi
    rw [hval,if_neg (Ne.symm hi),Complex.ofReal_zero]
    ring

theorem moment_distance (h : ℝ) (f : Index g → ℝ) (hf : ∀ i, |f i| ≤ 1) (D : Detector)
    (he : ∀ z, |f (tag g A B z) - D.value z| ≤ δ) :
    ‖moment g A B h f - observable D h‖ ≤ δ := by
  rw [moment_eq _ _ _ _ _ hf]
  let P := (binned g A B f hf).dilate (Real.sqrt h)
  let Q := D.dilate (Real.sqrt h)
  exact physical_distance P.value P.measurable P.bounded P.invariant
    Q.value Q.measurable Q.bounded Q.invariant (fun z => he (Real.sqrt h • z))

theorem moments (h : ℝ) (hA : A.cap ≤ 1) (hB : B.cap ≤ 1) :
    ‖moment g A B h (fun i => (raw g i).1) - observable A h‖ ≤ δ ∧
    ‖moment g A B h (fun i => (raw g i).2) - observable B h‖ ≤ δ := by
  have ht := tag_error g A B hA hB
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at ht
  exact ⟨moment_distance g A B h _ (fun _ => g.bound _) A (fun z => (ht z).1),
    moment_distance g A B h _ (fun _ => g.bound _) B (fun z => (ht z).2)⟩

end Joint

theorem operator_accuracy (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window us a)
    {h : ℝ} (hh : 0 < h) :
    let A := kMeter β ρ w
    let B := sensor β ρ w
    let g := Joint.grid h
    ‖Joint.moment g A B h (fun i => (Joint.raw g i).1) - Motion.Moving.observable A h‖ ≤ h ∧
    ‖Joint.moment g A B h (fun i => (Joint.raw g i).2) - Motion.Moving.observable B h‖ ≤ h := by
  have he := Joint.moments (Joint.grid h) _ _ h (kMeter_cap β ρ w) (sensor_cap β ρ w)
  exact ⟨he.1.trans (by simp [Joint.step,hh]),he.2.trans (by simp [Joint.step,hh])⟩

#print axioms Joint.moment_distance
#print axioms Joint.moments
#print axioms operator_accuracy
end ADM.Slice.Rod.StripeClock
