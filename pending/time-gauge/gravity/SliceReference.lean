import SliceReferenceRule
import SliceDualBlock
import SliceCausalBase

/-! # A reference spacetime satisfies the full seven-lapse hypothesis -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

open scoped Classical
open Pair
variable {x y : X} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- All seven operators act on the full common domain for S, with arbitrary
lapses and shifts also available. No quotient by physical solutions is taken. -/
def Reference.tests (f : Frame) (h : ℝ) (F : X → ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    Tests E h F x y where
  Ω := Surface
  χ := id
  o := slopeGraph F
  base := rfl
  n := Dual.normal f E S
  D := domain f S E
  const := Test.const f S
  left i := stable_coord f E (slopeGraph F) hx (component i)
  right j := stable_coord f E (slopeGraph F) hy (component j)
  H := generator E h (Direction.deform f (regular_one S) (regular_zero S))
  K k := generator E h (Direction.deform f (regular_pulse S k) (regular_zero S))
  R k := (Complex.I * (h:ℂ)) • generator E h
    (Direction.compose f (regular_one S) (regular_zero S) (regular_pulse S k) (regular_zero S))
  one := Reference.rule f E h (regular_one S) (slopeGraph F) hx hy
  pulse k := Reference.rule f E h (regular_pulse S k) (slopeGraph F) hx hy
  first k i j := by
    rw [generator,smul_smul]
    exact first_order E _ _ (slopeGraph F) hx (component i)
      (stable_coord f E (slopeGraph F) hy (component j))
  close k i j v := by
    rw [Symbol.br,hypersurface f E h (regular_one S) (regular_zero S)
      (regular_pulse S k) (regular_zero S)]

theorem Reference.covers {t h : ℝ} (hh : h ≠ 0)
    (ht : ∀ x, jet (fun y : X => (t,y)) x ∈ f.dom) :
    Pair.Covers f t h (Dual.inverse f E) := by
  refine ⟨ht,hh,fun x => Eventually.of_forall fun s => Dual.inverse_symm E f s x,?_⟩
  intro x y _ F ha
  let S : Finset X := {x,y}
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S]
  have hg : Good f S (slopeGraph F) := by
    apply Dual.good_on ha
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  let d := Reference.tests E f h F hx hy
  exact ⟨d,Dual.unitAt E d hg hx rfl,Dual.unitAt E d hg hy rfl⟩

theorem Reference.onBox {t : ℝ} (ht : ∀ x, jet (fun y : X => (t,y)) x ∈ f.dom) :
    OnBox (Dual.inverse f E) (Dual.metric f E) t :=
  ⟨fun x _ => Dual.inverse_symm E f t x,
    fun x _ => Dual.block_inverse E (Dual.covered_of_jet (ht x))⟩
#print axioms Reference.covers
#print axioms Reference.onBox

end ADM.Slice
