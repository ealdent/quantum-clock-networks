import SliceFrame

/-! # Lapse, shift and the field-dependent bracket -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


def jet (E : Surface) (x : X) : Jet := (E x,fderiv ℝ E x)

def line (E U : Surface) (r : ℝ) : Surface := E + r • U

def deform (f : Frame) (N : X → ℝ) (S : X → X) (E : Surface) (x : X) : V :=
  N x • f.n (jet E x) + fderiv ℝ E x (S x)

def lapseBracket (N : X → ℝ) (S : X → X) (M : X → ℝ) (T : X → X) (x : X) :=
  fderiv ℝ M x (S x) - fderiv ℝ N x (T x)

def shiftBracket (f : Frame) (N : X → ℝ) (S : X → X) (M : X → ℝ) (T : X → X)
    (E : Surface) (x : X) :=
  fderiv ℝ T x (S x) - fderiv ℝ S x (T x) +
    f.up (jet E x) (N x • fderiv ℝ M x - M x • fderiv ℝ N x)

def compose (f : Frame) (N : X → ℝ) (S : X → X) (M : X → ℝ) (T : X → X)
    (E : Surface) : Surface :=
  deform f (lapseBracket N S M T) (shiftBracket f N S M T E) E

@[simp] theorem line_zero (E U : Surface) : line E U 0 = E := by simp [line]

theorem line_apply (E U : Surface) (r : ℝ) (x : X) :
    line E U r x = E x + r • U x := rfl
#print axioms line_apply

end ADM.Slice
