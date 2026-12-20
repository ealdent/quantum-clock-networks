import Formal.ClockTwinMinimumSchedules

/-!
Strict comparison forces at least one branch whose two signed calendars are individually detectable. In particular it needs at least three distinct dates on each side on the very same branch.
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

variable {n : ℕ}

def Possible (C : Model U) (x : X → ℂ) (B : Model V) (y : Y → ℂ) (n : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (q : I → Query X Y) (t s : ℝ), (∀ i, (q i).cost ≤ n) ∧
    ∀ W, Allowed (UnitaryClock.total C) W → ∀ R, Allowed (UnitaryClock.total B) R →
      1/2 < rate q C x B y t s W R

theorem shared {q : Query X Y} (e : dot x x = 1) (h : dot y y = 1)
    (z : q.works C x B y) :
    OddPower.Ordered q.left ∧ OddPower.Ordered q.right ∧
      6 ≤ q.cost ∧ ¬ OddLag.Balanced C x ∧ ¬ OddLag.Balanced B y := by
  have u := OddPower.required e z.1
  have v := OddPower.required h z.2
  refine ⟨u,v,?_,fun a => OddLag.silent a e q.left z.1,fun a => OddLag.silent a h q.right z.2⟩
  exact Nat.add_le_add (three u) (three v)

theorem lower (e : dot x x = 1) (h : dot y y = 1) (q : Possible C x B y n) :
    6 ≤ n ∧ ¬ OddLag.Balanced C x ∧ ¬ OddLag.Balanced B y := by
  obtain ⟨I,F,Q,t,s,z,r⟩ := q
  obtain ⟨i,a⟩ := necessary Q C e B h t s r
  obtain ⟨_,_,u,v,w⟩ := shared e h a
  exact ⟨u.trans (z i),v,w⟩

theorem five (q : I → Query X Y) (C : Model U) (e : dot x x = 1)
    (B : Model V) (h : dot y y = 1) (n : ∀ i, (q i).cost ≤ 5) (t s : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ ∃ R, Allowed (UnitaryClock.total B) R ∧
      rate q C x B y t s W R ≤ 1/2 := by
  refine obstruction q C e B h (fun i v => ?_) t s
  have a := (shared e h v).2.2.1
  exact (show ¬6 ≤ 5 by decide) (a.trans (n i))

end ClockNetwork.TwinMinimum
