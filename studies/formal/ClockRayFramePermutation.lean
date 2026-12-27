import Formal.ClockRayFrameContrast

/-!
Read a permutation product on one copy of each pure state. Every permutation and hence the two-outcome interference test conserve any additive common energy.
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

def shuffle (X : Type) (p : Equiv.Perm Y) : Mat (Y → X) :=
  UnitaryAverage.relabel (fun x => x ∘ p)

def energy (Y : Type) [Fintype Y] (F : X → ℝ) (x : Y → X) := ∑ i, F (x i)

theorem moves (X : Type) [Fintype X] (p : Equiv.Perm Y) :
    BasisChange (shuffle X p) := by
  apply UnitaryAverage.permutation
  intro x y e
  funext i
  simpa using congrFun e (p.symm i)

theorem permutation (f : Y → X → ℂ) (p : Equiv.Perm Y) :
    shuffle X p *ᵥ tensor f = tensor (fun i => f (p.symm i)) := by
  funext x
  have e := Equiv.prod_comp p (fun i => f (p.symm i) (x i))
  simpa [Matrix.mulVec,dotProduct,shuffle,UnitaryAverage.relabel,tensor] using e

theorem overlap (f : Y → X → ℂ) (p : Equiv.Perm Y) :
    dot (tensor f) (shuffle X p *ᵥ tensor f) = loopValue p f := by
  rw [permutation,tensor_dot,loopValue]
  simpa using (Equiv.prod_comp p (fun i => dot (f i) (f (p.symm i)))).symm

omit [Fintype X] in
theorem fixed (F : X → ℝ) (p : Equiv.Perm Y) :
    ExchangeRead.Stationary (energy Y F) (shuffle X p) := by
  intro x y h
  have e : x ∘ p = y := by
    by_contra g
    simp [shuffle,UnitaryAverage.relabel,g] at h
  subst y
  exact (Equiv.sum_comp p (fun i => F (x i))).symm

theorem law {F : X → ℝ} (k : ExchangeRead.Stationary F U) (a : ℂ) :
    Commute (Epoch.law F) (mat (detector U a)) := by
  have h := Epoch.diagonal_law k
  have e := Epoch.diagonal_law (ρ:=U.conjTranspose) (F:=F) (by
    intro x y n
    apply Eq.symm
    apply k
    intro t
    simp [t] at n)
  rw [detector,BinarySign.matrix,Matrix.conjTranspose_smul]
  exact ((Commute.one_right (Epoch.law F)).smul_right ((2:ℂ)⁻¹)).add_right
    (((h.smul_right a).add_right (e.smul_right (star a))).smul_right ((4:ℂ)⁻¹))

theorem conserving (F : X → ℝ) (p : Equiv.Perm Y) (a : ℂ) :
    Commute (Epoch.law (energy Y F)) (mat (detector (shuffle X p) a)) :=
  law (fixed F p) a

end ClockNetwork.RayFrame
