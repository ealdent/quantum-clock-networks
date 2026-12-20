import Formal.ClockBatchReadStep

/-!
Replicate a finite list of settings. Its physical port count and set of delays depend only on the settings and replication count, independently of all answers.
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
variable {l : Layout} {n : ℕ} {Z : Type}

variable (q : Z → Bool × ℝ) (d : (Z → ℝ) → Bool) (n : ℕ)

def layout (q : Z → Bool × ℝ) (n : ℕ) : List Z → Layout
  | [] => empty
  | i :: l => block (q i) (layout q n l) n

theorem total (s : List Z) :
    size (layout q n s) = 3*s.length*n := by
  induction s with
  | nil => simp [layout,base]
  | cons i s ih => rw [layout,count,ih,List.length_cons];ring

theorem uses (u : Bool × ℝ) (l : Layout) (n : ℕ) (k : (block u l n).Ports) :
    (∃ j, (block u l n).date k = OddProbe.slots u.2 j) ∨
      ∃ j, (block u l n).date k = l.date j := by
  induction n with
  | zero => exact Or.inr ⟨k,rfl⟩
  | succ n ih =>
    change Fin 3 ⊕ (block u l n).Ports at k
    cases k with
    | inl j => exact Or.inl ⟨j,rfl⟩
    | inr j => exact ih j

theorem locations (s : List Z) (k : (layout q n s).Ports) :
    ∃ i j, (layout q n s).date k = OddProbe.slots (q i).2 j := by
  induction s with
  | nil => exact Empty.elim k
  | cons i s ih =>
    rcases uses (q i) (layout q n s) n k with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨i,j,h⟩
    obtain ⟨a,b,g⟩ := ih j
    exact ⟨a,b,h.trans g⟩

theorem realizes (X : Type) [Fintype X] (s : List Z) (w : Z → ℝ) :
    Realizes X (layout q n s) (ClockTrials.schedule q d n s w) := by
  induction s generalizing w with
  | nil => exact terminal X _
  | cons i s ih =>
    rw [layout,ClockTrials.schedule]
    apply repeats
    exact fun _ => ih _

theorem implementation [Fintype Z] (X : Type) [Fintype X] :
    ∃ l : Layout, size l = 3*Fintype.card Z*n ∧
      (∀ k, ∃ i j, l.date k = OddProbe.slots (q i).2 j) ∧
      Realizes X l (ClockTrials.run q d n) := by
  refine ⟨_,?_,locations q n univ.toList,realizes q d n X univ.toList 0⟩
  rw [total,length_toList,card_univ]

end ClockNetwork.BatchRead
