import Formal.RingPure

/-!
Full input spaces and the selected computational strings. A layout is
parametric in the laboratory dimensions and the choice of strings.
The injections record orthogonality before the assistance is inserted.
There is an idle fifth factor in the single-link case. It is never read.
-/
noncomputable section
namespace RingLabs
open RingTensor RingRows RingGram RingBell RingLocal RingPure
open Matrix
open scoped ComplexOrder MatrixOrder

structure Layout where
  dim : Site → ℕ
  pos : ∀ i, 0 < dim i
  a : Four × Bit ↪ Fin (dim .endA)
  c : Four × Bit ↪ Fin (dim .endC)
  b : Bit × Legs ↪ Fin (dim .hubB)
  p : Legs ↪ Fin (dim .satP)
  q : Legs ↪ Fin (dim .satQ)

abbrev Input (S : Layout) (i : Site) := Fin (S.dim i)
abbrev Labs (S : Layout) := ∀ i, Mat (Input S i)
abbrev Bras (S : Layout) := ∀ i, Input S i → ℂ
variable {S : Layout}

def rankOne (u : Bras S) : Labs S := fun i => pureBlock (u i)

def select (u : Bras S) : Row :=
  ((fun x i => u .endA (S.a (x,i)),fun x i => u .endC (S.c (x,i)),
    fun y i j => u .hubB (S.b (y,i,j))),
   fun a i => u .satP (S.p (a,i)),fun a i => u .satQ (S.q (a,i)))

def block {X Y I : Type*} (e : X × Y ↪ I) (x : X) : Y ↪ I :=
  ⟨fun y => e (x,y),fun _ _ h => (Prod.mk.inj (e.injective h)).2⟩

def read (H : Labs S) : Data :=
  (fun x => (H .endA).submatrix (block S.a x) (block S.a x),
   fun x => (H .endC).submatrix (block S.c x) (block S.c x),
   fun y => (H .hubB).submatrix (block S.b y) (block S.b y),
   fun a i => (H .satP (S.p (a,i)) (S.p (a,i))).re,
   fun a i => (H .satQ (S.q (a,i)) (S.q (a,i))).re)

def readLinear (S : Layout) : Labs S →ₗ[ℝ] Data where
  toFun := read
  map_add' H K := by
    simp only [read, Pi.add_apply, submatrix_add, Matrix.add_apply, Complex.add_re]
    rfl
  map_smul' t H := by
    simp only [read, Pi.smul_apply, submatrix_smul, Matrix.smul_apply, Complex.smul_re,
      RingHom.id_apply]
    rfl

theorem read_rank (u : Bras S) : read (rankOne u) = density (select u) := by
  simp only [read, rankOne, pure_diag]
  rfl

def Changes (p : Site) (H K : Labs S) := ∀ i, i ≠ p → K i = H i

theorem read_changes {p : Site} {H K : Labs S} (h : Changes p H K) :
    edit p (read H) (read K) = read K := by
  cases p
  · simp only [edit,A,B,C,P,Q,read,h .endC (by decide),h .hubB (by decide),
      h .satP (by decide),h .satQ (by decide)]
  · simp only [edit,A,B,C,P,Q,read,h .endA (by decide),h .hubB (by decide),
      h .satP (by decide),h .satQ (by decide)]
  · simp only [edit,A,B,C,P,Q,read,h .endA (by decide),h .endC (by decide),
      h .satP (by decide),h .satQ (by decide)]
  · simp only [edit,A,B,C,P,Q,read,h .endA (by decide),h .endC (by decide),
      h .hubB (by decide),h .satQ (by decide)]
  · simp only [edit,A,B,C,P,Q,read,h .endA (by decide),h .endC (by decide),
      h .hubB (by decide),h .satP (by decide)]

theorem bell_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (x y : ℝ) :
    bell (x • (1 : Mat I)) (y • (1 : Mat I)) = x * y := by
  rw [smul_left, smul_right]
  have a : bell (1 : Mat I) 1 = 1 := by
    simp [bell,Matrix.one_apply]
  rw [a,mul_one]

theorem tensor_one {I J : Type*} [DecidableEq I] [DecidableEq J] :
    tensor (1 : Mat I) (1 : Mat J) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = k <;> simp [tensor, Matrix.one_apply, h]

theorem identity_block {I J : Type*} [DecidableEq I] [DecidableEq J] (x : ℝ) (e : I ↪ J) :
    (x • (1 : Mat J)).submatrix e e = x • (1 : Mat I) := by
  ext i j
  simp [Matrix.one_apply]

end RingLabs
