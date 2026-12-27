import Formal.ClockRayFrameTest

/-!
Exact criterion for beating chance with one specimen at each port. A permutation suffices whenever any joint effect works. Conjugate Grams reduce the question to detecting an imaginary part.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

theorem excludes (h : Same f g) : ¬ Beats f g := by
  rintro ⟨M,_,w⟩
  obtain ⟨U,u,e⟩ := blocked h M
  exact (w U u).not_ge e

theorem exact_test (u : Normal f) (v : Normal g) :
    Beats f g ↔ ∃ p, loopValue p f ≠ loopValue p g := by
  constructor
  · intro h
    by_contra! e
    obtain ⟨_,w⟩ := phases u v e
    exact excludes (align w) h
  rintro ⟨_,e⟩
  exact distinguishes u v e

theorem equality (u : Normal f) (v : Normal g) :
    Same f g ↔ ∃ c, Compatible f g c := by
  constructor
  · intro h
    apply phases u v
    by_contra! e
    exact excludes h ((exact_test u v).mpr e)
  rintro ⟨_,a⟩
  exact align a

theorem criterion (u : Normal f) (v : Normal g) :
    Beats f g ↔ ¬ Same f g := by
  constructor
  · intro h p
    exact excludes p h
  rw [equality u v,characterization u v,exact_test u v]
  simp

theorem blind (f g : Y → X → ℂ) :
    ∃ M : Operator (Y → X), Fits M ∧ ∀ U, chance M f g U = 1/2 := by
  have h := UnitaryAverage.baseline (Y → X)
  refine ⟨UnitaryAverage.blind _,⟨Storage.yes_effect h.1,fun _ => h.2 _⟩,?_⟩
  intro U
  simp [chance,rate,read,probability,UnitaryAverage.blind,op]

def Mirror (f g : Y → X → ℂ) :=
  ∀ i j, dot (g i) (g j) = conj (dot (f i) (f j))

theorem reflected (e : Mirror f g) (p : Equiv.Perm Y) :
    loopValue p g = conj (loopValue p f) := by
  simp only [loopValue,e _,map_prod]

theorem sign (u : Normal f) (v : Normal g) (e : Mirror f g) :
    Beats f g ↔ ∃ p, (loopValue p f).im ≠ 0 := by
  rw [exact_test u v]
  apply exists_congr
  intro p
  rw [reflected e]
  simp [Complex.ext_iff,eq_neg_iff_add_eq_zero]

end ClockNetwork.RayFrame
