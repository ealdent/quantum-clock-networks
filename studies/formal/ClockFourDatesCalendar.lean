import Formal.ClockFourDatesEndpoints
import Mathlib.Data.Fin.Tuple.Sort

/-!
The prediction for a labelled set of four distinct dates is independent of port order. Omitting either endpoint gives chance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)

open FrameShell (Iso)
open ShellSign (record)
variable {Y : Type} [Fintype Y] {E : Matrix Y X ℂ} {v : ℝ}


def Inside (r : Fin 4 → ℕ) (s t : ℕ) : Prop :=
  Function.Injective r ∧ ∀ i, r i ∈ Set.Icc s (s+2*t)

def date (r : Fin 4 → ℕ) := r ∘ Tuple.sort r

def Covers (r : Fin 4 → ℕ) (s t : ℕ) :=
  s ∈ Set.range r ∧ (s+t) ∈ Set.range r ∧ (s+2*t) ∈ Set.range r

def prediction (f : ℕ → X → ℂ) (r : Fin 4 → ℕ) (s t : ℕ) :=
  if date r 0=s ∧ date r 3=s+2*t then score f t (date r 1-s) (date r 2-s) else 1/2

theorem Inside.strict (h : Inside r s t) : StrictMono (date r) :=
  (Tuple.monotone_sort r).strictMono_of_injective (h.1.comp (Tuple.sort r).injective)

theorem ranks (h : Inside r s t) :
    s ≤ date r 0 ∧ date r 0 < date r 1 ∧ date r 1 < date r 2 ∧ date r 2 < date r 3 ∧
    date r 3 ≤ s+2*t :=
  ⟨(h.2 _).1,h.strict (by decide),h.strict (by decide),h.strict (by decide),(h.2 _).2⟩

theorem bounds (h : Inside r s t) (i : Fin 4) : date r 0 ≤ r i ∧ r i ≤ date r 3 := by
  obtain ⟨k,rfl⟩ := (Tuple.sort r).surjective i
  exact ⟨h.strict.monotone (by omega : 0 ≤ k),h.strict.monotone (by omega : k ≤ 3)⟩

theorem coverage (h : Inside r s t) :
    Covers r s t ↔ (date r 0=s ∧ date r 3=s+2*t) ∧
    (date r 1-s=t ∨ date r 2-s=t) := by
  obtain ⟨a,b,c,d,e⟩ := ranks h
  constructor
  · rintro ⟨⟨i,g⟩,⟨j,k⟩,⟨l,m⟩⟩
    have y := (bounds h i).1
    have z := (bounds h l).2
    refine ⟨⟨by omega,by omega⟩,?_⟩
    obtain ⟨u,rfl⟩ := (Tuple.sort r).surjective j
    change date r u=s+t at k
    fin_cases u
    · change date r 0 = s+t at k; omega
    · change date r 1 = s+t at k; omega
    · change date r 2 = s+t at k; omega
    · change date r 3 = s+t at k; omega
  rintro ⟨⟨g,k⟩,u⟩
  refine ⟨⟨_,g⟩,?_,⟨_,k⟩⟩
  rcases u with u|u
  · exact ⟨_,show date r 1 = s+t by omega⟩
  exact ⟨_,show date r 2 = s+t by omega⟩

theorem omitted (u : Orbit f) (y : Orbit g) (q : Delayed f g t) (h : Inside r s t)
    (e : ¬(date r 0=s ∧ date r 3=s+2*t)) : Value (f ∘ r) (g ∘ r) (1/2) := by
  obtain ⟨a,b,c,d,j⟩ := ranks h
  have k (i : Fin 4) := bounds h i
  have p : ∀ i, r i - date r 0 < 2*t := fun i => by have := k i; omega
  have l (f : ℕ → X → ℂ) : (fun i => f (date r 0+(r i-date r 0))) = f ∘ r :=
    funext fun i => congrArg f (Nat.add_sub_of_le (k i).1)
  have v := LastWindow.align_prefix u y q.1 _ p (date r 0)
  rw [l,l] at v
  exact zero v

end ClockNetwork.FourDates
