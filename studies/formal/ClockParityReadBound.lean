import Formal.ClockParityReadLift
import Formal.ClockParityReadSplit

/-!
A joint effect cannot outperform the product of two single-clock biases when the bases may vary independently. The conclusion supplies actual bases, including at zero bias.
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

omit [Fintype X] [Fintype Y] in
theorem sub_left (D A : Mat X) (N : Mat Y) :
    (D-A) ⊗ₖ N = D ⊗ₖ N - A ⊗ₖ N :=
  map_sub (left N) D A

omit [Fintype X] [Fintype Y] in
theorem sub_right (D : Mat X) (N K : Mat Y) :
    D ⊗ₖ (N-K) = D ⊗ₖ N - D ⊗ₖ K :=
  map_sub (right D) N K

theorem difference (E : Operator X) (D A : Mat X) :
    probability E (D-A) = probability E D - probability E A := by
  rw [probability,mul_sub,Matrix.trace_sub,Complex.sub_re]
  rfl

theorem signed (s : Split D a) (r : Split N b) (v : Effect T) :
    probability T (D ⊗ₖ N) ≤ 2*a*b := by
  obtain ⟨P,Q,p,q,rfl,e,i⟩ := s
  obtain ⟨R,S,u,w,rfl,f,j⟩ := r
  have x := Complex.nonneg_iff.mp p.trace_nonneg
  have y := Complex.nonneg_iff.mp u.trace_nonneg
  have l := mul_le_mul i j y.1 (x.1.trans i)
  have z := (Frozen.interval (BatchRead.tensor p u) v).2
  have t := (Frozen.interval (BatchRead.tensor q w) v).2
  rw [Matrix.trace_kronecker,Complex.mul_re,← x.2,zero_mul,sub_zero] at z
  rw [Matrix.trace_kronecker,← e,← f,Complex.mul_re,← x.2,zero_mul,sub_zero] at t
  rw [sub_left,sub_right,sub_right,difference,difference,difference]
  linarith only [z,t,l,(Frozen.interval (BatchRead.tensor p w) v).1,
    (Frozen.interval (BatchRead.tensor q u) v).1]

theorem product_bound (g : Actions G) (k : IsCompact G) (p : D.IsHermitian)
    (d : D.trace = 0) (c : Ceiling G D a)
    (h : Actions H) (l : IsCompact H) (q : N.IsHermitian)
    (e : N.trace = 0) (r : Ceiling H N b) (v : Effect T) :
    ∃ U ∈ G, ∃ V ∈ H, probability T (changeBasis U D ⊗ₖ changeBasis V N) ≤ 2*a*b := by
  obtain ⟨A,m,s⟩ := mixture g p d c
  obtain ⟨K,w,t⟩ := mixture h q e r
  obtain ⟨U,j,V,i,y⟩ := both g k m h l w T
  exact ⟨U,j,V,i,y.trans (signed s t v)⟩

end ClockNetwork.ParityRead
