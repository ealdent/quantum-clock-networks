import Formal.ClockParityReadScore

/-!
An exact comparison theorem for two arbitrary binary quantum experiments with independent compact frame actions. The two optimal local sign decisions suffice at equal prior, even against unrestricted joint effects.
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

def Uniform (G : Set (Mat X)) (D : Mat X) (P : Operator X) (a : ℝ) :=
  Effect P ∧ ∀ U ∈ G, probability P (changeBasis U D) = a

def Optimal (G : Set (Mat X)) (D : Mat X) (P : Operator X) (a : ℝ) :=
  Uniform G D P a ∧ Ceiling G D a

theorem choose (g : Actions G) (k : IsCompact G) (h : D.IsHermitian) :
    ∃ P a, Optimal G D P a ∧ Fixed G (mat P) ∧ 0 ≤ a := by
  obtain ⟨A,m,f⟩ := UnitaryAverage.exists_fixed g D
  have u := hermitian h m
  let P := BinarySign.choice u
  have j : Fixed G (mat P) := fun U v => BinarySign.commutes_matrix u (f U v)
  obtain ⟨s,e,w⟩ := BinarySign.optimal u
  refine ⟨P,BinarySign.positive u,⟨⟨s,?_⟩,?_⟩,j,?_⟩
  · intro U v
    change (mat P * _).trace.re = _
    rw [UnitaryAverage.unchanged j g v,← UnitaryAverage.pairing j g m]
    exact e
  · intro T r
    obtain ⟨U,p,b⟩ := UnitaryAverage.actual m k g T
    exact ⟨U,p,b.trans (w _ r)⟩
  unfold BinarySign.positive BinarySign.gain
  exact sum_nonneg fun _ _ => le_max_right _ _

theorem exact_score (g : Actions G) (k : IsCompact G) (p : State A) (q : State B)
    (c : Optimal G (A-B) P a) (h : Actions H) (l : IsCompact H)
    (r : State K) (s : State L) (d : Optimal H (K-L) Q b) :
    Effect (agree P Q) ∧
    (∀ U ∈ G, ∀ V ∈ H, contest (agree P Q) A B K L U V = (1+a*b)/2) ∧
    ∀ T, Effect T → ∃ U ∈ G, ∃ V ∈ H, contest T A B K L U V ≤ (1+a*b)/2 := by
  refine ⟨valid c.1.1 d.1.1,?_,fun _ v => adverse g k p q c.2 h l r s d.2 v⟩
  intro U x V y
  have u : BasisChange U := g.preserves U x
  have v : BasisChange V := h.preserves V y
  rw [contest,agreement c.1.1 _ (FrameShell.valid_frame u p) (FrameShell.valid_frame v r)
    (FrameShell.valid_frame u q) (FrameShell.valid_frame v s),
    ← difference,← difference,← distribute,← distribute,c.1.2 _ x,d.1.2 _ y]

theorem comparison (g : Actions G) (k : IsCompact G) (p : State A) (q : State B)
    (h : Actions H) (l : IsCompact H) (r : State K) (s : State L) :
    ∃ P Q a b, Optimal G (A-B) P a ∧ Optimal H (K-L) Q b ∧
      Fixed G (mat P) ∧ Fixed H (mat Q) ∧ 0 ≤ a ∧ 0 ≤ b ∧ Effect (agree P Q) ∧
      (∀ U ∈ G, ∀ V ∈ H, contest (agree P Q) A B K L U V = (1+a*b)/2) ∧
      ∀ T, Effect T → ∃ U ∈ G, ∃ V ∈ H, contest T A B K L U V ≤ (1+a*b)/2 := by
  obtain ⟨P,a,u,i,x⟩ := choose g k (p.positive.1.sub q.positive.1)
  obtain ⟨Q,b,v,j,y⟩ := choose h l (r.positive.1.sub s.positive.1)
  exact ⟨P,Q,a,b,u,v,i,j,x,y,exact_score g k p q u h l r s v⟩

end ClockNetwork.ParityRead
