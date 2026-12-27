import Formal.ClockLastSignalStability

/-!
Two pointed unitaries have the same form when one unitary identifies their starts and intertwines the steps up to a scalar of unit modulus.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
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
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

structure Carries (U : Mat X) (x : X → ℂ) (V : Mat Y) (v : Y → ℂ)
    (B : Matrix Y X ℂ) (w : ℂ) : Prop where
  iso : Iso B
  onto : B * Bᴴ = 1
  unit : Complex.normSq w = 1
  first : B *ᵥ x = v
  intertwine : B * U = w • (V * B)

def Equivalent (U : Mat X) (x : X → ℂ) (V : Mat Y) (v : Y → ℂ) :=
  ∃ B w, Carries U x V v B w

variable {B : Matrix Y X ℂ} {D : Matrix Z Y ℂ} {u : Z → ℂ}

theorem Carries.reverse (c : Carries U x V v B w) :
    Carries V v U x Bᴴ (conj w) := by
  have e : Bᴴ * B = 1 := c.iso
  have p : conj w*w = 1 := by simpa only [pow_one] using LastWindow.cancel c.unit 1
  refine ⟨by rw [Iso,Matrix.conjTranspose_conjTranspose,c.onto],
    by rw [Matrix.conjTranspose_conjTranspose,e],by rw [Complex.normSq_conj,c.unit],?_,?_⟩
  · rw [← c.first,Matrix.mulVec_mulVec,e,Matrix.one_mulVec]
  have h := congrArg (fun A => Bᴴ * A * Bᴴ) c.intertwine
  dsimp only at h
  rw [← Matrix.mul_assoc,e,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,c.onto,Matrix.mul_one] at h
  rw [h,smul_smul,p,one_smul]

theorem Carries.compose (c : Carries U x V v B w) (r : Carries V v W u D q) :
    Carries U x W u (D*B) (w*q) := by
  have e : Bᴴ * B = 1 := c.iso
  have l : Dᴴ * D = 1 := r.iso
  refine ⟨?_,?_,by rw [map_mul,c.unit,r.unit,one_mul],
    by rw [← Matrix.mulVec_mulVec,c.first,r.first],?_⟩
  · rw [Iso,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ,
      l,Matrix.one_mul,e]
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc D B,
      c.onto,Matrix.mul_one,r.onto]
  · rw [Matrix.mul_assoc,c.intertwine,Matrix.mul_smul,← Matrix.mul_assoc,r.intertwine,
      Matrix.smul_mul,Matrix.mul_assoc,smul_smul]

theorem Equivalent.flip (c : Equivalent U x V v) : Equivalent V v U x := by
  obtain ⟨_,_,r⟩ := c
  exact ⟨_,_,r.reverse⟩

theorem Equivalent.trans (c : Equivalent U x V v) (r : Equivalent V v W u) :
    Equivalent U x W u := by
  obtain ⟨_,_,i⟩ := c
  obtain ⟨_,_,j⟩ := r
  exact ⟨_,_,i.compose j⟩

end ClockNetwork.LastForm
