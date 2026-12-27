import Formal.ClockGridRadiusSums

/-!
The pattern test depends on the two integer sums, the original density matrix and the slot labels. It involves no real delay or denominator.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridRadius
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}

open CompactGrid (Supports Least)
open FiniteLadder (OnGrid)
open SumCapacity (Can)
variable {v : Fin d → ℤ} {R : ℕ}

variable {S : Finset (Fin r → Site d)}


def pair (v : Fin d → ℤ) (X : I → Site d) :=
  (pos (Prod.fst ∘ X),offset v (Prod.fst ∘ X))

def HiddenOn (v : Fin d → ℤ) (r : ℕ) (I : Type) [Fintype I] :=
  ∀ S : Finset (I → Site d), Circuit (plain (band d r) I) S →
    SliceRead.Flat (pair v) S →
      ∀ k, SliceRead.Flat (fun x => (x k).1) S

def Hidden (v : Fin d → ℤ) (r : ℕ) := HiddenOn v r (Fin r)

theorem refine_sum (D : ℕ) (b : SliceRead.Flat (pair v) S) :
    SliceRead.Flat (PhaseDrift.frequency (ExchangeRead.localFreq (code D v))) S :=
  fun i x j y => together D (Prod.mk.inj (b i x j y))

theorem coarse (b : Fits v R) (m : 2*r*R < D)
    (h : SliceRead.Flat (PhaseDrift.frequency (ExchangeRead.localFreq (code D v))) S) :
    SliceRead.Flat (pair v) S := by
  intro X i Y j
  exact Prod.ext_iff.mpr ((separate (X:=Prod.fst ∘ X) (Y:=Prod.fst ∘ Y) b
    (D:=D) (by rwa [Fintype.card_fin])).mp (h X i Y j))

theorem hide (p : 0 < r) (h : r < d) (a : Ladder (code D v) B η)
    (z : ExactCost (ExchangeRead.localFreq (code D v)) (band d r) (r+1)) :
    Hidden v r := by
  intro S c b k X x Y y
  by_contra e
  have w : TimeRead.Varies (ExchangeRead.localFreq (code D v)) (band d r) (Fin r) :=
    ⟨S,c,refine_sum D b,k,fun t => e (a.first.injective (t X x Y y))⟩
  apply (threshold p h a).mp z
  simpa using (TimeRead.exact (BandClock.source p h.le) (Fin r)).mpr w

theorem works (p : 0 < r) (h : r < d) (a : Ladder (code D v) B η)
    (b : Fits v R) (m : 2*r*R < D) (g : Hidden v r) :
    ExactCost (ExchangeRead.localFreq (code D v)) (band d r) (r+1) := by
  apply (threshold p h a).mpr
  intro e
  have w := (TimeRead.exact (F:=ExchangeRead.localFreq (code D v))
    (BandClock.source p h.le) (Fin r)).mp (by simpa using e)
  obtain ⟨S,c,t,k,u⟩ := w
  exact u fun X x Y y => congrArg (code D v) (g S c (coarse b m t) k X x Y y)

end ClockNetwork.GridRadius
