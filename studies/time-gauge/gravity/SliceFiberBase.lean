import SliceCountable
import SliceReference
import SliceShift

/-! # Homogeneous spacetime matrices acting by multiplication on the history line -/
noncomputable section
namespace ADM.Slice.Fiber

open Pair Shift
open scoped BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

/-- Coordinates in order: slice time, history variable, and two spacetime indices. -/
abbrev Coeff := ℝ → ℝ → TiltIndex → TiltIndex → ℝ

/-- No continuity in the slice time, nor uniform bound across slices, is needed. -/
structure Bounds (A : Coeff) : Prop where
  cont : ∀ t i j, Continuous (fun η => A t η i j)
  bound : ∀ t i j, ∃ C : ℝ, ∀ η, |A t η i j| ≤ C

/-- The component identities needed at just one slice. -/
structure DualAt (G g : Coeff) (t : ℝ) : Prop where
  symm : ∀ η i j, G t η i j = G t η j i
  left : ∀ η i j, (∑ k, G t η i k * g t η k j) = if i = j then 1 else 0
  right : ∀ η i j, (∑ k, g t η i k * G t η k j) = if i = j then 1 else 0

def entry (A : Coeff) (hA : Bounds A) (t : ℝ) (i j : TiltIndex) : Op H :=
  meter (fun η => A t η i j) (hA.cont t i j) (hA.bound t i j)

def symbol (A : Coeff) (hA : Bounds A) (t : ℝ) (i j : TiltIndex) : ℝ →ᵇ ℂ :=
  realSymbol (fun η => A t η i j) (hA.cont t i j) (hA.bound t i j)

@[simp] theorem symbol_apply (A : Coeff) (hA : Bounds A) (t : ℝ) (i j : TiltIndex) (η : ℝ) :
    symbol A hA t i j η = (A t η i j : ℂ) := rfl

theorem entry_multiplier (A : Coeff) (hA : Bounds A) (t : ℝ) (i j : TiltIndex) :
    entry A hA t i j = multiplier (symbol A hA t i j) := rfl

theorem entry_selfAdjoint (A : Coeff) (hA : Bounds A) (t : ℝ) (i j : TiltIndex) :
    IsSelfAdjoint (entry A hA t i j) := meter_selfAdjoint _ _ _

theorem entry_commute {A B : Coeff} (hA : Bounds A) (hB : Bounds B)
    (s t : ℝ) (i j k l : TiltIndex) :
    Commute (entry A hA s i j) (entry B hB t k l) :=
  multiplier_commute _ _

def inverse (G : Coeff) (hG : Bounds G) : Pair.Field H := fun t _ =>
  ∑ i, ∑ j, (component i).smulRight ((component j).smulRight (entry G hG t i j))

def metric (g : Coeff) (hg : Bounds g) : ℝ → X → Block H := fun t _ =>
  Matrix.of (entry g hg t)

theorem metric_apply (g : Coeff) (hg : Bounds g) (t : ℝ) (x : X) (i j : TiltIndex) :
    metric g hg t x i j = entry g hg t i j := rfl

theorem inverse_apply (G : Coeff) (hG : Bounds G) (t : ℝ) (x : X) (u v : V) :
    inverse G hG t x u v =
      ∑ i, ∑ j, component i u • component j v • entry G hG t i j := by
  simp only [inverse, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply]

theorem inverse_entry (G : Coeff) (hG : Bounds G) (t : ℝ) (x : X) (i j : TiltIndex) :
    tiltMatrix (inverse G hG t x) i j = entry G hG t i j := by
  change inverse G hG t x (tiltAxis i) (tiltAxis j) = _
  simp [inverse_apply, Dual.component_axis, ite_smul]

variable {G g : Coeff} {f : Frame} {t : ℝ}

theorem inverse_symm (hG : Bounds G) (hD : DualAt G g t) (x : X) (u v : V) :
    inverse G hG t x u v = inverse G hG t x v u := by
  have hs (i j : TiltIndex) : entry G hG t i j = entry G hG t j i := by
    rw [entry_multiplier, entry_multiplier]
    apply congrArg multiplier
    apply BoundedContinuousFunction.ext
    intro η
    rw [symbol_apply, symbol_apply, hD.symm]
  rw [inverse_apply, inverse_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hs i j, smul_comm]

theorem inverse_commute (hG : Bounds G) (hg : Bounds g) (s t : ℝ) (x y : X)
    (u v w z : V) : Commute (inverse G hG s x u v) (inverse g hg t y w z) := by
  rw [inverse_apply, inverse_apply]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  refine Commute.sum_right _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ => ?_
  exact ((((entry_commute hG hg s t i j k l).smul_left (component j v)).smul_left
    (component i u)).smul_right (component l z)).smul_right (component k w)

theorem graphLaw (hG : Bounds G) (ht : ∀ z ∈ slopeBox, jet (fun w : X => (t,w)) z ∈ f.dom) :
    GraphLaw f t (inverse G hG) :=
  ⟨ht, fun x _ y _ _ F _ => inverse_commute hG hG (F x) (F y) x y _ _ _ _⟩

theorem product_entry {A B : Coeff} (hA : Bounds A) (hB : Bounds B)
    (i j : TiltIndex)
    (h : ∀ η, (∑ k, A t η i k * B t η k j) = if i = j then 1 else 0) :
    (∑ k, entry A hA t i k * entry B hB t k j) =
      if i = j then (1 : Op H) else 0 := by
  have hs : (∑ k, symbol A hA t i k * symbol B hB t k j) =
      if i = j then (1 : ℝ →ᵇ ℂ) else 0 := by
    apply BoundedContinuousFunction.ext
    intro η
    rw [BoundedContinuousFunction.sum_apply]
    simp only [BoundedContinuousFunction.mul_apply, symbol_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, h]
    split <;> simp
  simp only [entry_multiplier, ← map_mul, ← map_sum, hs]
  split <;> simp

theorem onBox (hG : Bounds G) (hg : Bounds g) (hD : DualAt G g t) :
    OnBox (inverse G hG) (metric g hg) t := by
  refine ⟨fun x _ => inverse_symm hG hD x, ?_⟩
  intro x _
  constructor
  · refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, metric_apply, inverse_entry, Matrix.one_apply]
    exact product_entry hg hG i j (fun η => hD.right η i j)
  · refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, metric_apply, inverse_entry, Matrix.one_apply]
    exact product_entry hG hg i j (fun η => hD.left η i j)

#print axioms entry_selfAdjoint
#print axioms inverse_commute
#print axioms graphLaw
#print axioms onBox

end ADM.Slice.Fiber
