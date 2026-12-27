import Formal.ClockBatchReadSchedule

/-!
For stationary clock pairs the single joint effect attains the exact conditional rates of the repeated experiment on each hidden source and sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BatchRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (mat op)
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {T : Operator X} {M N : Operator Y} {A ρ : Mat X} {B σ : Mat Y}
variable {F : X → ℝ} {G : Y → ℝ}
variable {P : Operator (I → X)} {Q R : Operator (J → X)}
open OddPath (Family table observe)
open ClockTrials (Law step report repeatAt)
variable {D E : Law Bool Bool} {u : Bool × ℝ}
variable {l : Layout} {n : ℕ} {Z : Type} [Fintype Z]
open OddPath (path reverse)
open OddTrial (response Robust)
open UnitaryClock (Model total)
open ShellSign (Allowed)
open Filter Topology
variable {U : Mat X} {C : Model U} {W : Mat (X × X)} {A₀ : Type} {f : A₀ → X → ℂ}
variable {q : Z → Bool × ℝ} {d : (Z → ℝ) → Bool} {v : ℝ}

def success (C : Model U) (x : X → ℂ) (s : I → ℝ) (M : Operator (I → X × X))
    (a : ℝ) (W : Mat (X × X)) (b : Bool) :=
  outcome b (RayFrame.read M (ShellSign.inputs C x (if b then s else -s) a W))

def Attains (C : Model U) (f : A₀ → X → ℂ) (s : I → ℝ) (v : ℝ) :=
  ∃ M, Fits M ∧ ∀ i a W, Allowed (UnitaryClock.total C) W →
    ∀ b, v ≤ success C (f i) s M a W b

theorem same (e : Normal f) (r : Realizes X l D) :
    ∃ M, Fits M ∧ ∀ i a W, Allowed (UnitaryClock.total C) W →
      ∀ b, success C (f i) l.date M a W b = D (response C f (i,b)) b := by
  obtain ⟨M,h,g⟩ := r
  refine ⟨M,h,fun i a W w b => ?_⟩
  cases b
  · have p : Ready (reverse (path C (f i) a W)) :=
      fun t => (ShellSign.state C (e i) (-OddProbe.slots t) a w).1
    rw [← OddPath.backward e i a w]
    exact g _ p false
  have p : Ready (path C (f i) a W) :=
    fun t => (ShellSign.state C (e i) (OddProbe.slots t) a w).1
  rw [← OddPath.direct e i a w]
  exact g _ p true

theorem physical (e : Normal f)
    (h : ∀ z, v ≤ ClockTrials.run q d n (response C f z) z.2) :
    ∃ l : Layout, size l = 3*Fintype.card Z*n ∧
      (∀ k, ∃ i j, l.date k = OddProbe.slots (q i).2 j) ∧ Attains C f l.date v := by
  obtain ⟨l,g,b,r⟩ := implementation q d n X
  obtain ⟨M,p,t⟩ := same (C:=C) e r
  refine ⟨l,g,b,M,p,fun i a W w c => ?_⟩
  rw [t i a W w c]
  exact h (i,c)

end ClockNetwork.BatchRead
