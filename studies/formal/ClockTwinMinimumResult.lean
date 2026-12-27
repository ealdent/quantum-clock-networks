import Formal.ClockTwinMinimumShort

/-!
The six-port threshold is exact. Finite sums of continuous responses cannot reduce the cost, and jointly symmetric laws are unnecessary. A single reflection-symmetric occupied energy law is already fatal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinMinimum
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}
open RelativeClock (Order parity mark Ports success)
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {n : ℕ} {δ : ℝ}

theorem use_six (v : Six C x B y) (k : 6 ≤ n) : Possible C x B y n := by
  obtain ⟨δ,h,T,_,f⟩ := v
  let d : Fin 3 → ℝ := ![0,δ/2,δ]
  have u : Short δ d := ⟨δ/2,δ,by linarith,by linarith,le_rfl,rfl⟩
  refine ⟨Unit,inferInstance,fun _ => branch d d T 1,0,0,fun _ => ?_,?_⟩
  · simpa [Query.cost,branch] using k
  intro W w R r
  let P := Equiv.refl (Fin 3)
  have a (i j : Bool) := (f d u d u P P rfl 0 W w.1 0 R r.1 i j).1
  have b : 1/2 < RelativeClock.average (success T C x d P 0 W B y d P 0 R) := by
    unfold RelativeClock.average
    linarith only [a true true,a true false,a false true,a false false]
  rw [single]
  simpa only [RelativeClock.average,RelativeClock.success,RelativeClock.correct,
    RelativeClock.trial,RelativeClock.schedule,Bool.false_eq_true,Bool.true_eq_false,
    ↓reduceIte,ParityRead.score] using b

theorem classification (C : Model U) (e : dot x x = 1) (B : Model V) (h : dot y y = 1)
    (n : ℕ) :
    Possible C x B y n ↔ 6 ≤ n ∧ ¬ OddLag.Balanced C x ∧ ¬ OddLag.Balanced B y :=
  ⟨lower e h,fun ⟨k,v,w⟩ => use_six (six e h v w) k⟩

theorem criterion (C : Model U) (e : dot x x = 1) (B : Model V) (h : dot y y = 1) :
    Six C x B y ↔ ¬ OddLag.Balanced C x ∧ ¬ OddLag.Balanced B y :=
  ⟨fun s => (lower e h (use_six s le_rfl)).2,fun p => six e h p.1 p.2⟩

theorem iff_six (C : Model U) (e : dot x x = 1) (B : Model V) (h : dot y y = 1) :
    (∃ n, Possible C x B y n) ↔ Six C x B y := by
  constructor
  · rintro ⟨n,q⟩
    exact (criterion C e B h).mpr (lower e h q).2
  exact fun v => ⟨6,use_six v le_rfl⟩

end ClockNetwork.TwinMinimum
