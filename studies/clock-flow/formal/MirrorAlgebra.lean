import ClockFlow.MirrorWords

/-! Checking singles and pairs is sufficient for every finite product. Equivalence on a larger source needs no invertibility of its marginal. -/
noncomputable section
namespace ClockFlow.MirrorOrder
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight balance ket)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B : Operator I} {C E : Operator J}
  {F : G → Operator I} {Z : G → Operator J}

def products (F : G → Operator I) (Z : G → Operator J) (S : Operator (I × J)) :=
  ∀ w : List G, visible (word F w) (word Z w) S

def pairs (F : G → Operator I) (Z : G → Operator J) (S : Operator (I × J)) :=
  (∀ i, visible (F i) (Z i) S) ∧ ∀ i j, visible (F i*F j) (Z i*Z j) S

theorem restrict (p : products F Z S) : pairs F Z S := by
  constructor
  · intro i
    simpa only [cons,nil,Matrix.mul_one] using p [i]
  intro i j
  simpa only [pair] using p [i,j]

theorem necessary (s : 0≤S) (f : ∀ i, F i ∈ unitary (Operator I))
    (z : ∀ i, Z i ∈ unitary (Operator J)) (p : pairs F Z S) :
    PhaseLaw.compatible F (forget S) := by
  have a := fun i => force s (f i) (z i) (p.1 i)
  refine ⟨fun i => preserves (nonneg_iff_posSemidef.mp s).isHermitian (f i) (z i) (a i),?_⟩
  intro i j
  exact Eq.trans (Eq.symm (p.2 i j)) (visible_of (reverse (a i) (a j)))

theorem sufficient (s : 0≤S) (f : ∀ i, F i ∈ unitary (Operator I))
    (z : ∀ i, Z i ∈ unitary (Operator J)) (p : ∀ i, visible (F i) (Z i) S)
    (h : PhaseLaw.compatible F (forget S)) : products F Z S := by
  intro w
  apply visible_of
  induction w with
  | nil => rw [nil,nil,copies,here,remote]
  | cons i w ih =>
    exact (iff_swapped (force s (f i) (z i) (p i)) ih (f i) (allowed f w)
      (z i) (allowed z w) s).mpr (exchange h i w)

theorem classification (s : 0≤S) (f : ∀ i, F i ∈ unitary (Operator I))
    (z : ∀ i, Z i ∈ unitary (Operator J)) : products F Z S ↔ pairs F Z S :=
  ⟨restrict,fun p => sufficient s f z p.1 (necessary s f z p)⟩

theorem attainable (r : GroundRelation.density R) (f : ∀ i, F i ∈ unitary (Operator I)) :
    products F (fun i => (F i)ᵀ) (common R) ↔ PhaseLaw.compatible F R := by
  have s := Remote.common_ok r
  have z := fun i => transposed (f i)
  constructor
  · intro p
    have h := necessary s.1.1.nonneg f z (restrict p)
    rwa [s.2] at h
  intro h
  exact sufficient s.1.1.nonneg f z (fun i => visible_of (transport r.1 (h.1 i)))
    (by rwa [s.2])

end ClockFlow.MirrorOrder
