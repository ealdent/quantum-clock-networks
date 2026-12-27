import Formal.ClockRankCostCount

/-!
There is one reference basis vector per distinct fuel.
The original product reference is recovered by an isometry
intertwining the two Hamiltonians. No auxiliary register needs
to be supplied in addition to this compressed reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir Storage
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
variable (n : ℕ) [NeZero n] (E : I → ℝ)

def tag : Rack I n → Values n E := Set.rangeFactorization (fuel n E 0)

omit [NeZero n] [DecidableEq I] in
theorem onto : Function.Surjective (tag n E) := by
  rintro ⟨x,y,rfl⟩
  exact ⟨y,rfl⟩

theorem full (y : Rack I n) : (bank n E 0).state y ≠ 0 := by
  change ∏ i, Reservoir.wave n (y i) ≠ 0
  exact prod_ne_zero_iff.mpr fun i _ => Compressed.nonzero n (y i)

def packed : Reference (Values n E) :=
  Compressed.reduce (tag n E) (bank n E 0).state Subtype.val (bank n E 0).normalized

def embed : Compressed.Copy (packed n E) (bank n E 0) :=
  Compressed.representation (tag n E) Subtype.val _ (full n E) rfl (onto n E)

variable {F K H P : Operator X}

theorem implementation (B : Bands K E)
    (f : SymmetricOp F) (s : SymmetricOp K) (w : Commute F K)
    (b : Sharp P) (c : Commute F P) :
    implements (F+K) (bank n E 0) (fun i => mixed 2 (quality n) (choice P i)) := by
  have z := Grouped.measurement (a:=1) B (supply n (fun i => 1*E i) 0) F f s w
    _ (Storage.binary b) (Storage.respects c)
  simpa only [one_mul,Complex.ofReal_one,one_smul] using z

theorem build (B : Bands K E) (h : H = F+K)
    (t : SymmetricOp H) (f : SymmetricOp F) (s : SymmetricOp K) (w : Commute F K)
    (b : Sharp P) (c : Commute F P) :
    reads H P (packed n E) (Reservoir.error n 2/2) := by
  subst H
  have m := (embed n E).reproduce t (implementation n E B f s w b c)
  obtain ⟨T,l,k,v⟩ := realizes _ _ m 0
  refine ⟨T,l,k,?_⟩
  intro u
  rw [v,show choice P 0 = P by simp [choice]]
  exact Storage.diluted b n u

end ClockNetwork.RankCost
