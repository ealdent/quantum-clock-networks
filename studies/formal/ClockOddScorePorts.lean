import Formal.ClockOddPowerList
import Formal.ClockLateSignOdds

/-!
Use the same three-port experiment in either tensor coordinates or list coordinates. The reindexing preserves effects, probabilities, projectors and the energy constraint.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

def pack (X : Type) : (Fin 3 → X) ≃ Three X where
  toFun a := ((a 0,a 1),a 2)
  invFun a := ![a.1.1,a.1.2,a.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv a := rfl

def link (X : Type) : Matrix (Fin 3 → X) (Three X) ℂ :=
  fun a b => if pack X a = b then 1 else 0

theorem iso (X : Type) [Fintype X] : Iso (link X) := by
  ext i j
  rw [Matrix.mul_apply]
  let q := fun z : Three X => star (if z=i then (1:ℂ) else 0) * (if z=j then 1 else 0)
  change (∑ z, q (pack X z)) = _
  rw [Equiv.sum_comp (pack X) q]
  simp [q,Matrix.one_apply,eq_comm]

theorem entry (A : Mat (Three X)) (i j : Fin 3 → X) :
    FrameShell.send (link X) A i j = A (pack X i) (pack X j) := by
  simp [FrameShell.send,Matrix.mul_apply,Matrix.conjTranspose_apply,link]

def bundle (A : Fin 3 → Mat X) := copies (A 0) (A 1) (A 2)

theorem joint_eq (A : Fin 3 → Mat X) :
    RayFrame.joint A = FrameShell.send (link X) (bundle A) := by
  ext i j
  rw [entry,RayFrame.joint,Fin.prod_univ_three]
  rfl

omit [Fintype Y] in
theorem off (F : Y → ℝ) {i j : Y} (h : i ≠ j) : Epoch.law F i j = 0 :=
  Matrix.diagonal_apply_ne _ h

theorem preserves (q : ∀ F, Commute (Epoch.law (CycleProbe.total F)) (mat T)) (F : X → ℝ) :
    Commute (Epoch.law (RayFrame.energy (Fin 3) F)) (mat (FrameShell.meter (link X) T)) := by
  have h : Epoch.law (RayFrame.energy (Fin 3) F) =
      FrameShell.send (link X) (Epoch.law (CycleProbe.total F)) := by
    ext i j
    rw [entry]
    by_cases t : i=j
    · subst j
      simp only [Epoch.law,Matrix.diagonal_apply_eq,RayFrame.energy,Fin.sum_univ_three]
      rfl
    rw [off _ t,off _ ((pack X).injective.ne t)]
  rw [FrameShell.meter,BinarySign.matrix,h,Commute,SemiconjBy,FrameShell.product (iso X),
    FrameShell.product (iso X),(q F).eq]

end ClockNetwork.OddScore
