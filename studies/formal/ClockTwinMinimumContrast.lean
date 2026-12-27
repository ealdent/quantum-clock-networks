import Formal.ClockTwinMinimumLaboratory

/-!
The contrast for any continuous response on two banks is a translated difference as soon as one bank is blind. The other bank may hold arbitrarily many readings.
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

abbrev Inputs (X I : Type) := I → Mat (X × X)
abbrev Response (X Y I J : Type) := Inputs X I × Inputs Y J → ℝ

def contrast (f : Response X Y I J) (P Q : Inputs X I) (A B : Inputs Y J) :=
  f (P,A) - f (P,B) - f (Q,A) + f (Q,B)

def edge (C : Model U) (x : X → ℂ) (d : I → ℝ)
    (B : Model V) (y : Y → ℂ) (l : J → ℝ)
    (f : Response X Y I J) (g : Frame X × Frame Y) :=
  contrast f (view C x d g.1) (view C x (-d) g.1) (view B y l g.2) (view B y (-l) g.2)

omit [Fintype J] in
theorem first (C : Model U) (e : dot x x = 1) (d : I → ℝ)
    (B : Model V) (y : Y → ℂ) (l : J → ℝ)
    {f : Response X Y I J} (c : Continuous f) (n : ¬ ShellSign.Detectable C x d (-d)) :
    Difference (edge C x d B y l f) := by
  obtain ⟨w,r⟩ := erase C e n
  refine ⟨fun g => f (view C x d g.1,view B y l g.2) - f (view C x d g.1,view B y (-l) g.2),
    ?_,(w,1),fun g => ?_⟩
  · have u := (smooth C x d).comp (continuous_fst (Y:=Frame Y))
    exact (c.comp (u.prodMk ((smooth B y l).comp continuous_snd))).sub
      (c.comp (u.prodMk ((smooth B y (-l)).comp continuous_snd)))
  simp only [edge,contrast,Prod.fst_mul,Prod.snd_mul,r,one_mul]
  ring

omit [Fintype I] in
theorem second (C : Model U) (x : X → ℂ) (d : I → ℝ)
    (B : Model V) (e : dot y y = 1) (l : J → ℝ)
    {f : Response X Y I J} (c : Continuous f) (n : ¬ ShellSign.Detectable B y l (-l)) :
    Difference (edge C x d B y l f) := by
  obtain ⟨w,r⟩ := erase B e n
  refine ⟨fun g => f (view C x d g.1,view B y l g.2) - f (view C x (-d) g.1,view B y l g.2),
    ?_,(1,w),fun g => ?_⟩
  · have u := (smooth B y l).comp (continuous_snd (X:=Frame X))
    exact (c.comp (((smooth C x d).comp continuous_fst).prodMk u)).sub
      (c.comp (((smooth C x (-d)).comp continuous_fst).prodMk u))
  simp only [edge,contrast,Prod.fst_mul,Prod.snd_mul,r,one_mul]
  ring

end ClockNetwork.TwinMinimum
