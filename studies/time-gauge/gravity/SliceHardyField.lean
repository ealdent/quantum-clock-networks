import SliceHardyCompression
import SliceDirectSpace
import SliceFamilyDerivative

/-! # The two event fields after positive frequency compression -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Hardy
open MeasureTheory Pair Shift
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum.Motion (Launch)
open Signal (segment)
open scoped BoundedContinuousFunction Classical

variable {s c a T ε r t h p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {ψ : H}

open Family
variable {x : X} {R : Surface}


def upperField (G : Pair.Field H) : Pair.Field Space := fun t x =>
  ((ContinuousLinearMap.compL ℝ V (Op H) (Op Space)) ((compress embed).restrictScalars ℝ)).comp
    (G t x)

def lowerField (g : ℝ → X → Block H) (t : ℝ) (x : X) : Block Space :=
  Matrix.of fun i j => compress embed (g t x i j)

theorem upperField_apply (G : Pair.Field H) (t : ℝ) (x : X) (v w : V) :
    upperField G t x v w = compress embed (G t x v w) := rfl

theorem upperField_entry (G : Pair.Field H) (t : ℝ) (x : X) (i j : TiltIndex) :
    tiltMatrix (upperField G t x) i j = compress embed (tiltMatrix (G t x) i j) := rfl

theorem lowerField_entry (g : ℝ → X → Block H) (t : ℝ) (x : X) (i j : TiltIndex) :
    lowerField g t x i j = compress embed (g t x i j) := rfl

variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)

theorem inverse_continuous (t : ℝ) (i k : TiltIndex) :
    Continuous (fun x => tiltMatrix (spacetime b q hT t x) i k) :=
  (Direct.spacetime_joint b q hT).comp
    (f := fun x : X => (((t,x),tiltAxis i,tiltAxis k) : V × V × V))
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)

theorem metric_continuous (t : ℝ) (i k : TiltIndex) :
    Continuous (fun x => Family.tensor b q hT t x i k) :=
  (Direct.lower_continuous b q hT i k).comp (f := fun x : X => (t,x)) (continuous_const.prodMk continuous_id)

#print axioms upperField_apply
#print axioms upperField_entry
#print axioms lowerField_entry
#print axioms inverse_continuous
#print axioms metric_continuous

end Hardy

end ADM.Slice
