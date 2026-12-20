import Formal.ClockOddScoreAdverse

/-!
Exact equal-prior minimax value on three independent stationary pairs. At every common starting date an energy-preserving basis can enforce the bound, including against unrestricted effects.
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

def Optimal (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (s : ℝ) :=
  (∃ M, Storage.Sharp M ∧ Fits M ∧ ∀ t W, BasisChange W →
    ShellSign.outcome C x d (-d) M t W = s) ∧
  ∀ M, Effect M → ∀ t, ∃ W, Allowed (UnitaryClock.total C) W ∧
    ShellSign.outcome C x d (-d) M t W ≤ s

def score (C : Model U) (x : X → ℂ) (u v t : ℝ) :=
  points (triangle (OddLag.weight C x) C.F u v t)

theorem mirror (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) :
    Mirror (ShellSign.list C x d) (ShellSign.list C x (-d)) := by
  intro i j
  rw [OddLag.dates,OddLag.dates,Pi.neg_apply,Pi.neg_apply,neg_sub_neg,← neg_sub,OddLag.negative]

theorem optimum (C : Model U) (e : dot x x = 1) (d : Fin 3 → ℝ) :
    Optimal C x d (points (edge (ShellSign.list C x d))) := by
  have r := UnitaryClock.encoded C
  have h := ShellSign.prepared C e d
  have b := ShellSign.prepared C e (-d)
  have w := mirror C x d
  constructor
  · obtain ⟨M,k,y,z⟩ := sharp r h b w
    refine ⟨M,k,y,fun t W u => ?_⟩
    rw [ShellSign.actual,ShellSign.score]
    exact z _ (UnitaryAverage.compose u (UnitaryClock.shift _ _))
  intro M p t
  obtain ⟨W,q,j⟩ := adverse r (UnitaryClock.shell C) h b w p
  obtain ⟨l,a⟩ := ShellSign.remove q (UnitaryClock.localLaw C) t
  exact ⟨_,l,by rw [ShellSign.actual,ShellSign.score,a];exact j⟩

theorem physical (C : Model U) (e : dot x x = 1) (u v t : ℝ) :
    Optimal C x (dates (three u v) t) (score C x u v t) := by
  rw [score,← OddPower.triple]
  exact optimum C e _

end ClockNetwork.OddScore
