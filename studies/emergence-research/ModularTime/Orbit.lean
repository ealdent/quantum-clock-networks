import ModularTime.Phases
import ModularTime.Ceiling

/-! A matrix-valued orbit, arbitrary positive effects, and their pullback.
All results allow a sector to be subnormalized. -/
namespace ModularTime
open Matrix Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

def sandwich {J : Type*} (p : J → ℂ) (X : Matrix J J ℂ) : Matrix J J ℂ :=
  Matrix.of fun u v => p u * conj (p v) * X u v

theorem sandwich_pos {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℂ) {X : Matrix J J ℂ} (hx : X.PosSemidef) :
    (sandwich p X).PosSemidef := by
  have eq : sandwich p X = diagonal p * X * diagonal (star p) := by
    ext u v
    rw [mul_diagonal, diagonal_mul]
    change p u * conj (p v) * X u v = p u * X u v * conj (p v)
    ring
  rw [eq]
  simpa using hx.mul_mul_conjTranspose_same (diagonal p)

def orbit (z : Fin n → ℂ) (X : Block (Fin n) I) (t : Fin n) :=
  sandwich (fun u => (z u.1)^t.val) X

omit [Fintype I] [DecidableEq I] in
theorem entry (z : Fin n → ℂ) (X : Block (Fin n) I) (t : Fin n) (u v : Fin n × I) :
    orbit z X t u v = beat (z u.1) (z v.1) t * X u v := by
  simp [orbit, sandwich, beat, mul_pow]

structure Reader (E : Fin n → Block (Fin n) I) : Prop where
  pos : ∀ t, (E t).PosSemidef
  total : ∑ t, E t = 1

def rewind (z : Fin n → ℂ) (E : Fin n → Block (Fin n) I) :=
  ∑ t, orbit (fun i => conj (z i)) (E t) t

omit [Fintype I] [DecidableEq I] in
theorem rewind_apply (z : Fin n → ℂ) (E : Fin n → Block (Fin n) I) (u v : Fin n × I) :
    rewind z E u v = ∑ t, beat (z v.1) (z u.1) t * E t u v := by
  simp only [rewind, Matrix.sum_apply, entry, beat, starRingEnd_self_apply]
  simp only [mul_comm]

theorem Reader.seed {E : Fin n → Block (Fin n) I} (he : Reader E)
    {z : Fin n → ℂ} (f : Frame z) : Seed (rewind z E) := by
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mp
    exact sum_nonneg fun t _ => (sandwich_pos _ (he.pos t)).nonneg
  · intro r i j
    rw [rewind_apply]
    simp only [same (f.unit r), one_mul, ← Matrix.sum_apply, he.total, one_apply,
      Prod.mk.injEq, true_and]

def covariant (z : Fin n → ℂ) (Y : Block (Fin n) I) (t : Fin n) :=
  (n:ℂ)⁻¹ • orbit z Y t

theorem covariant_sum {z : Fin n → ℂ} (f : Frame z) {Y : Block (Fin n) I} (hy : Seed Y) :
    ∑ t, covariant z Y t = 1 := by
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [covariant, Matrix.sum_apply, Matrix.smul_apply, entry, smul_eq_mul,
    ← mul_sum, ← sum_mul, f.orthogonal, one_apply, Prod.mk.injEq]
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt r.isLt).ne'
  by_cases e : r = s
  · subst s
    rw [hy.diag]
    simp [h]
  · simp [e]

theorem covariant_reader {z : Fin n → ℂ} (f : Frame z) {Y : Block (Fin n) I} (hy : Seed Y) :
    Reader (covariant z Y) := by
  refine ⟨fun t => ?_, covariant_sum f hy⟩
  have nn : 0 ≤ (n:ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]
    simp
  exact (sandwich_pos _ hy.pos).smul nn

omit [Fintype I] [DecidableEq I] in
theorem rewind_covariant {z : Fin n → ℂ} (f : Frame z) (Y : Block (Fin n) I) :
    rewind z (covariant z Y) = Y := by
  ext u v
  rw [rewind_apply]
  have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt u.1.isLt).ne'
  have k (t : Fin n) : beat (z v.1) (z u.1) t * covariant z Y t u v = (n:ℂ)⁻¹ * Y u v := by
    simp only [covariant, Matrix.smul_apply, smul_eq_mul, entry]
    rw [mul_left_comm, ← mul_assoc (beat _ _ _), unitBeat (f.unit v.1) (f.unit u.1), one_mul]
  simp [k, h]

end
end ModularTime
