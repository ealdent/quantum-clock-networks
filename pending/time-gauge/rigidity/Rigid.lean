import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- A dial with readings κ and a system with basis ι. Matrices act on
   pairs (reading, system index). The constraint has no interaction when
   it is a clock matrix on the readings plus a system matrix. A frame
   keeps every reading and acts on the system by g k at reading k.
   The readings are labels. They are not ordered. -/
namespace DialRigidity
open Matrix
variable {κ ι F : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] [Field F]

/-- Constraint with clock matrix h and system matrix s and no interaction. -/
def free (h : Matrix κ κ F) (s : Matrix ι ι F) : Matrix (κ × ι) (κ × ι) F :=
  Matrix.of fun p q =>
    (if p.2 = q.2 then h p.1 q.1 else 0) + (if p.1 = q.1 then s p.2 q.2 else 0)

/-- Change of description that keeps every dial reading. -/
def frame (g : κ → Matrix ι ι F) : Matrix (κ × ι) (κ × ι) F :=
  Matrix.of fun p q => if p.1 = q.1 then g p.1 p.2 q.2 else 0

theorem left_block (g : κ → Matrix ι ι F) (h : Matrix κ κ F) (s : Matrix ι ι F)
    (l k : κ) (i j : ι) :
    (frame g * free h s) (l,i) (k,j) =
      h l k * g l i j + (if l = k then (g l * s) i j else 0) := by
  simp only [Matrix.mul_apply, frame, free, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp only [if_true, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro b _ hb; simp [hb]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · by_cases e : l = k
      · simp [e]
      · simp [e]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hl; exact absurd (Finset.mem_univ l) hl

theorem right_block (g : κ → Matrix ι ι F) (h : Matrix κ κ F) (s : Matrix ι ι F)
    (l k : κ) (i j : ι) :
    (free h s * frame g) (l,i) (k,j) =
      h l k * g k i j + (if l = k then (s * g k) i j else 0) := by
  simp only [Matrix.mul_apply, frame, free, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp only [if_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · by_cases e : l = k
      · simp [e]
      · simp [e]
  · intro b _ hb
    simp [hb]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Across two different readings the two system frames differ by the
    ratio of the clock matrix elements. -/
theorem edge {g : κ → Matrix ι ι F} {h h' : Matrix κ κ F} {s s' : Matrix ι ι F}
    (eq : frame g * free h s = free h' s' * frame g) {l k : κ} (ne : l ≠ k) :
    h l k • g l = h' l k • g k := by
  ext i j
  have e := congrFun (congrFun eq (l,i)) (k,j)
  rw [left_block, right_block, if_neg ne, if_neg ne, add_zero, add_zero] at e
  simpa using e

/-- At one reading the frame intertwines the two system matrices up to
    the change in the clock's diagonal entry. -/
theorem diagonal {g : κ → Matrix ι ι F} {h h' : Matrix κ κ F} {s s' : Matrix ι ι F}
    (eq : frame g * free h s = free h' s' * frame g) (k : κ) :
    h k k • g k + g k * s = h' k k • g k + s' * g k := by
  ext i j
  have e := congrFun (congrFun eq (k,i)) (k,j)
  rw [left_block, right_block, if_pos rfl, if_pos rfl] at e
  simpa using e

/-- Block of an arbitrary constraint between two readings. -/
def blockOf (M : Matrix (κ × ι) (κ × ι) F) (l k : κ) : Matrix ι ι F :=
  Matrix.of fun i j => M (l,i) (k,j)

/-- **Detection.** Let M be any constraint and suppose some frame that
    keeps the dial removes all interaction from it. Then the block of M
    between two different readings is the frame at one reading undone by
    the frame at the other, times a clock matrix element. -/
theorem seen {g : κ → Matrix ι ι F} {M : Matrix (κ × ι) (κ × ι) F}
    {h : Matrix κ κ F} {s : Matrix ι ι F}
    (eq : frame g * M = free h s * frame g) {l k : κ} (ne : l ≠ k) :
    g l * blockOf M l k = h l k • g k := by
  ext i j
  have e := congrFun (congrFun eq (l,i)) (k,j)
  rw [right_block, if_neg ne, add_zero] at e
  rw [Matrix.smul_apply, smul_eq_mul, ← e]
  simp only [Matrix.mul_apply, frame, blockOf, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hl; exact absurd (Finset.mem_univ l) hl

omit [DecidableEq ι] in
/-- Entry of a frame applied to any constraint. -/
theorem frame_mul (g : κ → Matrix ι ι F) (M : Matrix (κ × ι) (κ × ι) F) (l k : κ) (i j : ι) :
    (frame g * M) (l,i) (k,j) = (g l * blockOf M l k) i j := by
  simp only [Matrix.mul_apply, frame, blockOf, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- **Complete test.** A frame removes all interaction from a constraint
    exactly when it turns every block between different readings into a
    number times the frame, and every block at one reading into the same
    system matrix plus a number. The first condition is what the loop
    test examines. The second concerns single readings. -/
theorem freed_iff (g : κ → Matrix ι ι F) (M : Matrix (κ × ι) (κ × ι) F)
    (h : Matrix κ κ F) (s : Matrix ι ι F) :
    frame g * M = free h s * frame g ↔
      ∀ l k, g l * blockOf M l k = h l k • g k + (if l = k then s * g k else 0) := by
  constructor
  · intro eq l k
    ext i j
    have e := congrFun (congrFun eq (l,i)) (k,j)
    rw [frame_mul, right_block] at e
    rw [e]
    by_cases c : l = k
    · simp [c]
    · simp [c]
  · intro hyp
    ext ⟨l, i⟩ ⟨k, j⟩
    rw [frame_mul, right_block, hyp l k]
    by_cases c : l = k
    · simp [c]
    · simp [c]

/-- Two readings joined by a nonzero clock matrix element. -/
def joined (h : Matrix κ κ F) (a b : κ) : Prop := a ≠ b ∧ (h a b ≠ 0 ∨ h b a ≠ 0)

/-- The system frames at two readings agree up to a nonzero number. -/
def aligned (g : κ → Matrix ι ι F) (a b : κ) : Prop := ∃ c : F, c ≠ 0 ∧ g b = c • g a

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem aligned_refl (g : κ → Matrix ι ι F) (a : κ) : aligned g a a :=
  ⟨1, one_ne_zero, (one_smul _ _).symm⟩

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem aligned_symm {g : κ → Matrix ι ι F} {a b : κ} (r : aligned g a b) : aligned g b a := by
  obtain ⟨c, c0, e⟩ := r
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [e, smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem aligned_trans {g : κ → Matrix ι ι F} {a b d : κ}
    (r : aligned g a b) (t : aligned g b d) : aligned g a d := by
  obtain ⟨c, c0, e⟩ := r
  obtain ⟨c', c0', e'⟩ := t
  exact ⟨c' * c, mul_ne_zero c0' c0, by rw [e', e, smul_smul]⟩

theorem aligned_of_entry {g : κ → Matrix ι ι F} {h h' : Matrix κ κ F} {s s' : Matrix ι ι F}
    (eq : frame g * free h s = free h' s' * frame g) (nz : ∀ k, g k ≠ 0)
    {l k : κ} (ne : l ≠ k) (hl : h l k ≠ 0) : aligned g k l := by
  have e := edge eq ne
  have hk : h' l k ≠ 0 := by
    intro z
    rw [z, zero_smul] at e
    exact nz l ((smul_eq_zero.mp e).resolve_left hl)
  refine ⟨h' l k / h l k, div_ne_zero hk hl, ?_⟩
  have : g l = (h l k)⁻¹ • (h l k • g l) := by rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
  rw [this, e, smul_smul]
  congr 1
  field_simp

/-- **Rigidity.** If the readings are connected by nonzero clock matrix
    elements, a change of description that keeps the dial and keeps the
    constraint free of interaction acts on the system in the same way at
    every reading, up to a number for each reading. The split into clock
    and system is then unique. -/
theorem rigid {g : κ → Matrix ι ι F} {h h' : Matrix κ κ F} {s s' : Matrix ι ι F}
    (eq : frame g * free h s = free h' s' * frame g) (nz : ∀ k, g k ≠ 0)
    (conn : ∀ a b, Relation.ReflTransGen (joined h) a b) (a b : κ) :
    aligned g a b := by
  induction conn a b with
  | refl => exact aligned_refl g a
  | tail _ step ih =>
    refine aligned_trans ih ?_
    obtain ⟨ne, hz | hz⟩ := step
    · exact aligned_symm (aligned_of_entry eq nz ne hz)
    · exact aligned_of_entry eq nz (Ne.symm ne) hz

/-- **The law is fixed.** Where the frame is invertible, the two system
    matrices differ by a change of basis and an added number. -/
theorem law {g : κ → Matrix ι ι F} {h h' : Matrix κ κ F} {s s' : Matrix ι ι F}
    (eq : frame g * free h s = free h' s' * frame g) (k : κ) (ginv : Matrix ι ι F)
    (inv : g k * ginv = 1) :
    s' = g k * s * ginv + (h k k - h' k k) • (1 : Matrix ι ι F) := by
  have d := diagonal eq k
  have e : s' * g k = g k * s + (h k k - h' k k) • g k := by
    rw [sub_smul, ← add_sub_assoc, eq_sub_iff_add_eq, add_comm (g k * s), d, add_comm]
  calc s' = s' * (g k * ginv) := by rw [inv, Matrix.mul_one]
    _ = (g k * s + (h k k - h' k k) • g k) * ginv := by rw [← Matrix.mul_assoc, e]
    _ = g k * s * ginv + (h k k - h' k k) • (1 : Matrix ι ι F) := by
        rw [Matrix.add_mul, Matrix.smul_mul, inv]

/-- A frame cannot stop the system unless it was already still. If the
    new system matrix is a number, so was the old one. -/
theorem not_frozen {g : κ → Matrix ι ι F} {h h' : Matrix κ κ F} {s : Matrix ι ι F} (c : F)
    (eq : frame g * free h s = free h' (c • (1 : Matrix ι ι F)) * frame g)
    (k : κ) (ginv : Matrix ι ι F) (inv : g k * ginv = 1) (inv' : ginv * g k = 1) :
    s = (c - (h k k - h' k k)) • (1 : Matrix ι ι F) := by
  have l := law eq k ginv inv
  have m : g k * s * ginv = (c - (h k k - h' k k)) • (1 : Matrix ι ι F) := by
    rw [sub_smul, l]; simp
  calc s = ginv * (g k * s * ginv) * g k := by
        rw [Matrix.mul_assoc (g k), ← Matrix.mul_assoc ginv, inv', Matrix.one_mul,
          Matrix.mul_assoc, inv', Matrix.mul_one]
    _ = (c - (h k k - h' k k)) • (1 : Matrix ι ι F) := by
        rw [m, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, inv']

/-- **Where rigidity ends.** In any ring, if the clock part d fails to
    commute with a frame g by exactly g times the system part s, the
    frame carries the constraint d + s to the constraint d, in which the
    system does nothing. `not_frozen` says that no clock matrix on a
    finite connected dial has such a frame unless s is a number. A
    derivative with respect to a continuous reading has one. -/
theorem derivative {R : Type*} [Ring R] (d s g : R) (der : d * g - g * d = g * s) :
    g * (d + s) = d * g := by
  rw [mul_add, ← der]; abel

/-- The same with any system part on each side. If the clock part
    differentiates, a frame can exchange a system part s, which may vary
    with the reading, for any other s'. -/
theorem retarget {R : Type*} [Ring R] (d s s' g : R) (der : d * g - g * d = g * s - s' * g) :
    g * (d + s) = (d + s') * g := by
  rw [mul_add, add_mul, sub_eq_sub_iff_add_eq_add.mp der, add_comm]

/-- Without connecting elements there is no rigidity. If the clock
    matrix is diagonal on the dial, every frame built from matrices that
    commute with the system matrix keeps the constraint. -/
theorem loose (g : κ → Matrix ι ι F) (h : Matrix κ κ F) (s : Matrix ι ι F)
    (diag : ∀ l k, l ≠ k → h l k = 0) (comm : ∀ k, g k * s = s * g k) :
    frame g * free h s = free h s * frame g := by
  ext ⟨l, i⟩ ⟨k, j⟩
  rw [left_block, right_block]
  by_cases e : l = k
  · subst e; simp [comm]
  · simp [e, diag l k e]

/-! Two readings joined by the clock. The system matrix Z is present at
    reading 1 and absent at reading 0. Every closed walk on two readings
    retraces itself and its block product is a number, so the loop test
    is passed. No frame frees the clock. -/
section Switched

def Zq : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

def switched : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  Matrix.of fun p q =>
    (if p.1 ≠ q.1 ∧ p.2 = q.2 then 1 else 0) + (if p.1 = 1 ∧ q.1 = 1 then Zq p.2 q.2 else 0)

theorem switched_01 : blockOf switched 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockOf, switched]

theorem switched_10 : blockOf switched 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockOf, switched]

theorem switched_00 : blockOf switched 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockOf, switched]

theorem switched_11 : blockOf switched 1 1 = Zq := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockOf, switched]

/-- The round trip between the two readings gives a number. -/
theorem switched_loop : blockOf switched 0 1 * blockOf switched 1 0 = (1 : ℚ) • 1 := by
  rw [switched_01, switched_10, one_smul, mul_one]

/-- **The loop test is not sufficient on a finite dial.** No frame that
    is invertible at reading 0 removes the interaction. -/
theorem switched_not_free :
    ¬ ∃ (g : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) (h s : Matrix (Fin 2) (Fin 2) ℚ),
        IsUnit (g 0) ∧ frame g * switched = free h s * frame g := by
  rintro ⟨g, h, s, ⟨u, hu⟩, eq⟩
  have blocks := (freed_iff g switched h s).mp eq
  have b01 := blocks 0 1
  have b00 := blocks 0 0
  have b11 := blocks 1 1
  rw [switched_01, mul_one, if_neg (by decide), add_zero] at b01
  rw [switched_00, mul_zero, if_pos rfl] at b00
  rw [switched_11, if_pos rfl] at b11
  -- the system matrix is a number
  have hs : s = (-(h 0 0)) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    have e : s * g 0 = ((-(h 0 0)) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) * g 0 := by
      rw [smul_mul_assoc, one_mul, neg_smul]
      exact eq_neg_of_add_eq_zero_right b00.symm
    rw [← hu] at e
    exact (Units.mul_left_inj u).mp e
  -- so Z would be a number
  have z : g 0 * Zq = g 0 * ((h 1 1 - h 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [b01, smul_mul_assoc, b11, hs, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      neg_smul, ← sub_eq_add_neg, ← sub_smul, smul_comm]
  rw [← hu] at z
  have zz := (Units.mul_right_inj u).mp z
  have a := congrFun (congrFun zz 0) 0
  have b := congrFun (congrFun zz 1) 1
  simp [Zq] at a b
  linarith

end Switched

#print axioms left_block
#print axioms right_block
#print axioms edge
#print axioms diagonal
#print axioms seen
#print axioms freed_iff
#print axioms aligned_of_entry
#print axioms rigid
#print axioms law
#print axioms not_frozen
#print axioms derivative
#print axioms retarget
#print axioms loose
#print axioms switched_loop
#print axioms switched_not_free
end DialRigidity
