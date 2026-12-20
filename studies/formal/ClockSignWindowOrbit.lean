import Formal.ClockRayFrameResult

/-!
An ordered pure clock is a sequence with shift-invariant inner products. This admits arbitrary consecutive orthogonality and is automatically satisfied by an orbit of any fixed unitary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}

structure Orbit (f : ℕ → X → ℂ) : Prop where
  normal : Normal f
  shift : ∀ k i j, dot (f (k+i)) (f (k+j)) = dot (f i) (f j)

def sectionOf (f : ℕ → X → ℂ) (n : ℕ) (i : Fin n) := f i.val
def lag (f : ℕ → X → ℂ) (l : ℕ) := dot (f 0) (f l)
def Window (f g : ℕ → X → ℂ) (n : ℕ) := Beats (sectionOf f n) (sectionOf g n)

theorem cut (u : Orbit f) (n : ℕ) : Normal (sectionOf f n) :=
  fun i => u.normal i.val

theorem stationary (u : Orbit f) (i l : ℕ) :
    dot (f i) (f (i+l)) = lag f l := by
  simpa [lag] using u.shift i 0 l

theorem move (u : Orbit f) (n k : ℕ) :
    ∃ U : Mat X, BasisChange U ∧ ∀ i : Fin n, U *ᵥ (f i.val) = f (k+i.val) := by
  apply (gram (f:=sectionOf f n) (g:=fun i => f (k+i.val))).mpr
  exact fun i j => (u.shift _ _ _).symm

theorem unitary (h : ∀ i, f (i+1) = U *ᵥ f i) (b : BasisChange U)
    (z : dot (f 0) (f 0) = 1) : Orbit f := by
  have e : ∀ k i j, dot (f (k+i)) (f (k+j)) = dot (f i) (f j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i j
      rw [Nat.succ_add,Nat.succ_add,h,h,preserve b,ih]
  exact ⟨fun i => by simpa using (e i 0 0).trans z,e⟩

theorem frame (u : Orbit f) (h : BasisChange U) :
    Orbit (fun k => U *ᵥ f k) :=
  ⟨still u.normal h,fun k i j => by rw [preserve h,preserve h,u.shift]⟩

end ClockNetwork.SignWindow
