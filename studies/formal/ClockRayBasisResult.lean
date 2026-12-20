import Formal.ClockRayBasisTest

/-!
At most r labels of the first list suffice as a common comparison set against every second list. One additional label detects any possible discrepancy, where r is the rank of the first list.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayBasis
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {s t r : Finset Y} {i j : Y}

variable [Fintype Y]

theorem universal (u : Normal f) :
    ∃ s : Finset Y, s.card ≤ rank f univ ∧ ∀ g : Y → X → ℂ, Normal g →
      (Beats f g ↔ ∃ i, Beats (take f (insert i s)) (take g (insert i s))) := by
  obtain ⟨s,b,e⟩ := common u
  exact ⟨s,b,fun _ v => tested u v e⟩

theorem short (u : Normal f) (v : Normal g) (h : Beats f g) :
    ∃ s : Finset Y, s.card ≤ rank f univ + 1 ∧ Beats (take f s) (take g s) := by
  obtain ⟨s,b,e⟩ := universal u
  obtain ⟨i,t⟩ := (e g v).mp h
  exact ⟨insert i s,(card_insert_le _ _).trans (Nat.add_le_add_right b _),t⟩

theorem products (u : Normal f) (v : Normal g) :
    Beats f g ↔ ∃ s : Finset Y, s.card ≤ rank f univ + 1 ∧
      ∃ p : Equiv.Perm s, loopValue p (take f s) ≠ loopValue p (take g s) := by
  constructor
  · intro h
    obtain ⟨s,q,b⟩ := short u v h
    exact ⟨s,q,(exact_test (prepared u _) (prepared v _)).mp b⟩
  rintro ⟨s,_,e⟩
  exact (criterion u v).mpr fun m => RayFrame.excludes (restrict m s)
    ((exact_test (prepared u _) (prepared v _)).mpr e)

theorem imaginary (u : Normal f) (v : Normal g) (e : Mirror f g) :
    Beats f g ↔ ∃ s : Finset Y, s.card ≤ rank f univ + 1 ∧
      ∃ p : Equiv.Perm s, (loopValue p (take f s)).im ≠ 0 := by
  have w (s : Finset Y) : Mirror (take f s) (take g s) := fun i j => e i.val j.val
  rw [products u v]
  apply exists_congr
  intro s
  rw [← RayFrame.sign (prepared u s) (prepared v s) (w s),
    exact_test (prepared u s) (prepared v s)]

end ClockNetwork.RayBasis
