import Formal.ClockParityReadMean

/-!
An actual basis attains at most a prescribed mixture score, including when a fixed auxiliary matrix is tensored on either side. No assumption that the auxiliary matrix is positive is needed.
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

def left (K : Mat Y) : Mat X →ₗ[ℝ] Mat (X × Y) where
  toFun A := A ⊗ₖ K
  map_add' A B := Matrix.add_kronecker A B K
  map_smul' a A := Matrix.smul_kronecker a A K

def right (D : Mat X) : Mat Y →ₗ[ℝ] Mat (X × Y) where
  toFun K := D ⊗ₖ K
  map_add' A B := Matrix.kronecker_add D A B
  map_smul' a A := Matrix.kronecker_smul a D A

theorem actual (g : Actions G) (k : IsCompact G) (m : A ∈ mixes G D)
    (L : Mat X →ₗ[ℝ] Mat Z) (T : Operator Z) :
    ∃ U ∈ G, probability T (L (changeBasis U D)) ≤ probability T (L A) := by
  have c : Continuous (fun R => probability T (L R)) :=
    Complex.continuous_re.comp (((continuous_const (y:=mat T)).mul
      L.continuous_of_finiteDimensional).matrix_trace)
  have u : Continuous (fun U : Mat X => changeBasis U D) :=
    (continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose
  obtain ⟨W,p,t⟩ := k.exists_isMinOn ⟨1,g.id⟩ (c.comp u).continuousOn
  let b := probability T (L (changeBasis W D))
  let S := {R : Mat X | b ≤ probability T (L R)}
  have h : IsClosed S := isClosed_le continuous_const c
  refine ⟨W,p,?_⟩
  change A ∈ S
  apply closure_minimal _ h m
  apply convexHull_min
  · rintro _ ⟨U,r,rfl⟩
    exact t r
  intro R r B s x y i j w
  have a := add_le_add (mul_le_mul_of_nonneg_left (show b ≤ probability T (L R) from r) i)
    (mul_le_mul_of_nonneg_left (show b ≤ probability T (L B) from s) j)
  rw [← add_mul,w,one_mul] at a
  change b ≤ probability T (L _)
  rwa [map_add,map_smul,map_smul,probability,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Complex.add_re,
    Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]

theorem both (g : Actions G) (k : IsCompact G) (m : A ∈ mixes G D)
    (h : Actions H) (l : IsCompact H) (w : K ∈ mixes H N) (T : Operator (X × Y)) :
    ∃ U ∈ G, ∃ V ∈ H, probability T (changeBasis U D ⊗ₖ changeBasis V N) ≤
      probability T (A ⊗ₖ K) := by
  obtain ⟨U,p,u⟩ := actual g k m (left K) T
  obtain ⟨V,r,v⟩ := actual h l w (right (changeBasis U D)) T
  exact ⟨U,p,V,r,v.trans u⟩

end ClockNetwork.ParityRead
