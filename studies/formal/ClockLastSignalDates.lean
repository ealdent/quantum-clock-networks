import Formal.ClockLastWindowOperational

/-!
Any labelled triple, including unsorted and repeated dates, has an exact minimax success probability given by the imaginary part of one product.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def mark (f : ℕ → X → ℂ) (i j k : ℕ) :=
  dot (f i) (f j) * dot (f j) (f k) * dot (f k) (f i)

def signal (f : ℕ → X → ℂ) (i j k : ℕ) := |(mark f i j k).im|

def inputs (f : ℕ → X → ℂ) (i j k : ℕ) :=
  CycleProbe.copies (ray (f i)) (ray (f j)) (ray (f k))

def success (f : ℕ → X → ℂ) (i j k : ℕ) := 1/2 + signal f i j k / Real.sqrt 3

theorem phase (f : ℕ → X → ℂ) (i j k : ℕ) :
    CycleProbe.phase (ray (f i)) (ray (f j)) (ray (f k)) = mark f i j k := by
  rw [CycleProbe.phase,SpreadPair.trace_vectors]
  rfl

theorem reflected (r : Mirror f g) (i j k : ℕ) :
    mark g i j k = conj (mark f i j k) := by
  simp only [mark,r _ _,map_mul]

theorem optimum (u : Orbit f) (v : Orbit g) (r : Mirror f g) (i j k : ℕ) :
    CycleMaximum.Exact (inputs f i j k) (inputs g i j k) (success f i j k) := by
  have e := FrameOrder.products (LateSign.prepared u i) (LateSign.prepared u j)
    (LateSign.prepared u k) (LateSign.prepared v i) (LateSign.prepared v j)
    (LateSign.prepared v k) (LateSign.same_pairs r i j) (LateSign.same_pairs r j k)
    (LateSign.same_pairs r i k)
  rw [phase,phase,reflected r,FrameOrder.imaginary_axis] at e
  exact e

theorem rotate (f : ℕ → X → ℂ) (i j k : ℕ) :
    signal f i j k = signal f j k i := by
  have h : mark f i j k = mark f j k i := by unfold mark; ring
  rw [signal,signal,h]

theorem swap (f : ℕ → X → ℂ) (i j k : ℕ) :
    signal f i j k = signal f j i k := by
  have h : mark f j i k = conj (mark f i j k) := by
    simp only [mark,map_mul,dual]
    ring
  rw [signal,signal,h,Complex.conj_im,abs_neg]

theorem translate (u : Orbit f) (s i j k : ℕ) :
    mark f (s+i) (s+j) (s+k) = mark f i j k := by
  simp only [mark,u.shift]

theorem center (u : Orbit f) (s t : ℕ) :
    signal f s (s+t) (s+2*t) = |(triangle f t t).im| := by
  have h := translate u s 0 t (t+t)
  rw [add_zero,← two_mul] at h
  rw [signal,h,LateSign.edges u,← two_mul]
  rfl

end ClockNetwork.LastSignal
