import Formal.ClockRelativeClockShuffle

/-!
Allow independent energy-preserving frames for two stationary clocks. Each frame is repeated on three ports within its own clock. The single-clock bound supplies the sign ceiling for each factor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RelativeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions)
open UnitaryClock (Model)
open ShellSign (Allowed)
open ParityRead (agree)
open OddScore (edge)
open BlindFrame (repeatOn)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {W : Mat (X × X)} {R : Mat (Y × Y)}
variable {d l : Fin 3 → ℝ} {t s a b : ℝ}

local instance (priority := 2000) : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i=j)

abbrev Ports (X : Type) := Fin 3 → X × X

def group (C : Model U) := repeatOn (Fin 3) '' {W | Allowed (UnitaryClock.total C) W}

local instance (priority := 2000) : DecidableEq (Ports X) := fun i j => Classical.propDecidable (i=j)
local instance (priority := 2100) : DecidableEq (X × X) := fun i j => Classical.propDecidable (i=j)

theorem actions (C : Model U) : Actions (group C) where
  id := ⟨1,⟨UnitaryAverage.identity _,Commute.one_right _⟩,BlindFrame.identity _ _⟩
  mul := by
    rintro _ ⟨U,g,rfl⟩ _ ⟨V,h,rfl⟩
    exact ⟨U*V,OddFlip.together g h,(BlindFrame.mul (Fin 3) U V).symm⟩
  preserves := by
    rintro _ ⟨U,h,rfl⟩
    exact BlindFrame.preserves (Fin 3) h.1

theorem compact (C : Model U) : IsCompact (group C) := by
  have k : Continuous (repeatOn (Fin 3) (X:=X × X)) :=
    continuous_matrix (fun x y => by
      change Continuous (fun A : Mat (X × X) => ∏ i : Fin 3, A (x i) (y i))
      exact continuous_finset_prod _ fun i _ => continuous_id.matrix_elem (x i) (y i))
  exact (OddFlip.compact C).image k

def sample (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (t : ℝ) (W : Mat (X × X)) :=
  RayFrame.joint (ShellSign.inputs C x d t W)

def bias (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) :=
  2 * |mark C x d| / Real.sqrt 3

theorem state (C : Model U) (e : dot x x = 1) (d : Fin 3 → ℝ)
    (t : ℝ) (w : BasisChange W) : State (sample C x d t W) := by
  rw [sample,ShellSign.underlying]
  exact RayFrame.prepared (ShellSign.normal (UnitaryClock.encoded C)
    (ShellSign.prepared C e d)) (UnitaryAverage.compose w (UnitaryClock.shift _ _))

theorem acted (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (t : ℝ) (W : Mat (X × X)) :
    changeBasis (repeatOn (Fin 3) W) (sample C x d t 1) = sample C x d t W := by
  rw [sample,BlindFrame.action,sample]
  simp only [ShellSign.inputs,changeBasis,Matrix.conjTranspose_one,one_mul,mul_one]
  rfl

theorem ceiling (C : Model U) (e : dot x x = 1) (d : Fin 3 → ℝ) (t : ℝ) :
    ParityRead.Ceiling (group C) (sample C x d t 1 - sample C x (-d) t 1) (bias C x d) := by
  intro M h
  obtain ⟨W,w,y⟩ := (OddScore.optimum C e d).2 M h t
  refine ⟨_,⟨W,w,rfl⟩,?_⟩
  rw [ParityRead.distribute,acted,acted,ParityRead.difference]
  change (probability M (sample C x d t W) + 1 - probability M (sample C x (-d) t W))/2 ≤
    1/2 + |mark C x d| / Real.sqrt 3 at y
  rw [bias,mul_div_assoc]
  linarith only [y]

end ClockNetwork.RelativeClock
