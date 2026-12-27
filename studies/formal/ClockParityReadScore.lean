import Formal.ClockParityReadBound
import Formal.ClockBatchReadBorn

/-!
The two signs are fair and independent. A yes answer means agreement. The four-state comparison is an affine function of one product of signed state differences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ParityRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {A B C D U : Mat X} {K L M N V : Mat Y}
variable {E P : Operator X} {Q : Operator Y} {T : Operator (X × Y)}
variable {G : Set (Mat X)} {H : Set (Mat Y)} {a b : ℝ}

def score (T : Operator (X × Y)) (A B : Mat X) (K L : Mat Y) :=
  (probability T (A ⊗ₖ K) + (1-probability T (A ⊗ₖ L)) +
    (1-probability T (B ⊗ₖ K)) + probability T (B ⊗ₖ L))/4

theorem factor (T : Operator (X × Y)) (A B : Mat X) (K L : Mat Y) :
    score T A B K L = 1/2 + probability T ((A-B) ⊗ₖ (K-L))/4 := by
  rw [score,sub_left,sub_right,sub_right,difference,difference,difference]
  ring

theorem distribute (U A B : Mat X) :
    changeBasis U (A-B) = changeBasis U A - changeBasis U B := by
  rw [changeBasis,mul_sub,sub_mul]
  rfl

def contest (T : Operator (X × Y)) (A B : Mat X) (K L : Mat Y) (U : Mat X) (V : Mat Y) :=
  score T (changeBasis U A) (changeBasis U B) (changeBasis V K) (changeBasis V L)

theorem adverse (g : Actions G) (k : IsCompact G) (p : State A) (q : State B)
    (c : Ceiling G (A-B) a)
    (h : Actions H) (l : IsCompact H) (r : State K) (s : State L)
    (d : Ceiling H (K-L) b) (v : Effect T) :
    ∃ U ∈ G, ∃ V ∈ H, contest T A B K L U V ≤ (1+a*b)/2 := by
  obtain ⟨U,u,V,w,z⟩ := product_bound g k
    (p.positive.1.sub q.positive.1) (by rw [Matrix.trace_sub,p.normalized,q.normalized,sub_self]) c
    h l (r.positive.1.sub s.positive.1)
    (by rw [Matrix.trace_sub,r.normalized,s.normalized,sub_self]) d v
  refine ⟨U,u,V,w,?_⟩
  rw [contest,factor,← distribute,← distribute]
  linarith only [z]

def agree (P : Operator X) (Q : Operator Y) := BatchRead.branch P Q (1-Q)

theorem valid (h : Effect P) (k : Effect Q) : Effect (agree P Q) :=
  BatchRead.valid h k (Abstain.complement k)

theorem conserve {F : X → ℝ} {J : Y → ℝ}
    (p : Commute (Epoch.law F) (mat P)) (q : Commute (Epoch.law J) (mat Q)) :
    Commute (Epoch.law (BatchRead.jointEnergy F J)) (mat (agree P Q)) := by
  refine BatchRead.conserved p q ?_
  rw [mat,map_sub,LinearMap.toMatrix'_one]
  exact (Commute.one_right _).sub_right q

theorem yes (h : Effect P) (q : Operator Y) (p : State A) (r : State K) :
    probability (agree P q) (A ⊗ₖ K) =
      1/2 + (2*probability P A-1)*(2*probability q K-1)/2 := by
  rw [agree,BatchRead.evaluate h p,Epoch.other r]
  ring

theorem agreement (h : Effect P) (q : Operator Y) (p : State A) (r : State K)
    (w : State B) (s : State L) :
    score (agree P q) A B K L =
      (1+(probability P A-probability P B)*(probability q K-probability q L))/2 := by
  rw [score,yes h q p r,yes h q p s,yes h q w r,yes h q w s]
  ring

end ClockNetwork.ParityRead
