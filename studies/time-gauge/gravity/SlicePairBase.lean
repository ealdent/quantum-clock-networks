import SliceSymbolTests
import SliceSlopeFrame
import SliceTilt

/-! # Fixed spacetime indices and graph conormals for the two-point test -/
noncomputable section
namespace ADM.Slice.Pair
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
abbrev Field (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := ℝ → X → TiltMetric (Op E)
abbrev Index := TiltIndex × TiltIndex
abbrev Block (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Matrix TiltIndex TiltIndex (Op E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : X → ℝ} {x y p q : X} {h t s : ℝ}

/-- The four scalar coordinates used in the multiplication tests. -/
def component : TiltIndex → V →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ ℝ X
  | some i => (ContinuousLinearMap.proj i : Cov).comp (ContinuousLinearMap.snd ℝ ℝ X)

theorem component_time (v : V) : component none v = v.1 := rfl
theorem component_space (v : V) (i : Fin 3) : component (some i) v = v.2 i := rfl

/-- Graph slope from the actual first jet, in the fixed marked coordinates. -/
def slope (F : X → ℝ) (x : X) : X := fun i => fderiv ℝ F x (TorusSpace.axis i)

theorem slope_eq (hp : ∀ v, fderiv ℝ F x v = dotProduct p v) : slope F x = p := by
  ext i
  simp [slope, hp, dotProduct, TorusSpace.axis]

/-- Contraction with (1,-p). In particular no change of the spatial sign is
hidden in going from the scalar coordinate multipliers to `TiltUnit`. -/
theorem conormal (p : X) (n : TiltIndex → Op E) :
    ∑ i, (component i (tiltCovector p)) • n i = tiltBeta p n := by
  simp [Fintype.sum_option, component_time, component_space, tiltCovector, tiltBeta,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem separated (hs : SlopeSeparated x y) : Symbol.Separated x y := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨i, fun he => hi ((Real.cos_eq_one_iff _).mpr he)⟩

/-- The inverse metric components, with the time index given by `none`. -/
def inverseReads (G : Field E) (ij : Index) (t : ℝ) (x : X) : Op E :=
  tiltMatrix (G t x) ij.1 ij.2

def metricReads (g : ℝ → X → Block E) (ij : Index) (t : ℝ) (x : X) : Op E :=
  g t x ij.1 ij.2

#print axioms slope_eq
#print axioms conormal
#print axioms separated
end ADM.Slice.Pair
