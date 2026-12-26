import Formal.RingRows
import Mathlib.Analysis.Matrix.Order

/-!
The Born rule on a single normalized Bell state, and on a tensor product
of two such states. All matrices act on the full auxiliary inputs before
the Bell states are inserted. No inversion of an effect is needed.
-/
noncomputable section
namespace RingGram
open Matrix RingTensor
open scoped ComplexConjugate ComplexOrder MatrixOrder

abbrev Mat (I : Type*) := Matrix I I ℂ

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

structure BlockOK (M : Mat I) : Prop where
  positive : M.PosSemidef
  bound : M.trace.re ≤ 1

/-- Compressed trace-one effects need only be subnormalized. -/
def gram (A : Matrix J I ℂ) := Aᴴ * A
def total (A : Matrix J I ℂ) : ℝ := ∑ j, ∑ i, ‖A j i‖^2

theorem star_square (z : ℂ) : conj z * z = ↑(‖z‖^2) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem factor {M : Mat I} (h : M.PosSemidef) : ∃ A : Mat I, M = gram A := by
  classical
  obtain ⟨A,eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose] at eq
  exact ⟨A,eq⟩

omit [Fintype I] in
theorem gram_apply (A : Matrix J I ℂ) (i k : I) :
    gram A i k = ∑ j, conj (A j i) * A j k := by
  simp [gram, Matrix.mul_apply]

omit [Fintype I] in
theorem gram_diag (A : Matrix J I ℂ) (i : I) :
    (gram A i i).re = ∑ j, ‖A j i‖^2 := by
  simp only [gram_apply, star_square, Complex.re_sum, Complex.ofReal_re]

theorem gram_mass (A : Matrix J I ℂ) : (gram A).trace.re = total A := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, gram_diag, total]
  exact Finset.sum_comm

theorem diag_pos {M : Mat I} (h : M.PosSemidef) (i : I) : 0 ≤ (M i i).re := by
  obtain ⟨A, rfl⟩ := factor h
  rw [gram_diag]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem diag_le {M : Mat I} (h : M.PosSemidef) (i : I) : (M i i).re ≤ M.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.single_le_sum (fun j _ => diag_pos h j) (Finset.mem_univ i)

theorem restrict {M : Mat I} (h : BlockOK M) (e : J ↪ I) :
    BlockOK (M.submatrix e e) := by
  refine ⟨h.positive.submatrix e, le_trans ?_ h.bound⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Complex.re_sum]
  rw [← Finset.sum_map (f := fun i => (M i i).re) Finset.univ e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => diag_pos h.positive i)

/-- Expectation of M ⊗ N on d^(-1/2) ∑ᵢ |i,i⟩. In particular there
is no extra conjugation of N in this entrywise expression. -/
def bell (M N : Mat I) : ℝ :=
  (∑ i, ∑ j, M i j * N i j).re / Fintype.card I

def amplitude (A : Matrix J I ℂ) (B : Matrix K I ℂ) (p : J × K) : ℂ :=
  ∑ i, A p.1 i * B p.2 i

theorem expand (A : Matrix J I ℂ) (B : Matrix K I ℂ) :
    ∑ i, ∑ j, gram A i j * gram B i j = ∑ p, conj (amplitude A B p) * amplitude A B p := by
  let f (ij : I × I) (p : J × K) :=
    (conj (A p.1 ij.1) * A p.1 ij.2) * (conj (B p.2 ij.1) * B p.2 ij.2)
  calc
    _ = ∑ ij : I × I, ∑ p : J × K, f ij p := by
      simp only [Fintype.sum_prod_type, gram_apply, Finset.sum_mul_sum, f]
    _ = ∑ p : J × K, ∑ ij : I × I, f ij p := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fintype.sum_prod_type, f, amplitude, map_sum, map_mul, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem bell_gram (A : Matrix J I ℂ) (B : Matrix K I ℂ) :
    bell (gram A) (gram B) = RingTensor.sq (amplitude A B) / Fintype.card I := by
  simp only [bell, expand, star_square, Complex.re_sum, Complex.ofReal_re, RingTensor.sq]

omit [Fintype J] [Fintype K] in
theorem cauchy (A : Matrix J I ℂ) (B : Matrix K I ℂ) (p : J × K) :
    ‖amplitude A B p‖^2 ≤ (∑ i, ‖A p.1 i‖^2) * (∑ i, ‖B p.2 i‖^2) := by
  have bound : ‖amplitude A B p‖ ≤ ∑ i, ‖A p.1 i‖ * ‖B p.2 i‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => A p.1 i * B p.2 i)
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem amp_mass (A : Matrix J I ℂ) (B : Matrix K I ℂ) :
    RingTensor.sq (amplitude A B) ≤ total A * total B := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun p _ => cauchy A B p)).trans_eq
  rw [Fintype.sum_prod_type, total, total, Finset.sum_mul_sum]

theorem bell_bounds [Nonempty I] {M N : Mat I} (hM : BlockOK M) (hN : BlockOK N) :
    0 ≤ bell M N ∧ bell M N ≤ 1 := by
  obtain ⟨A,hA⟩ := factor hM.positive
  obtain ⟨B,hB⟩ := factor hN.positive
  change M = gram A at hA
  change N = gram B at hB
  have a := hM.bound
  have b := hN.bound
  rw [hA, gram_mass] at a
  rw [hB, gram_mass] at b
  rw [hA,hB,bell_gram]
  have d : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have z : 0 ≤ RingTensor.sq (amplitude A B) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nb : 0 ≤ total B := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have t := mul_le_mul a b nb zero_le_one
  exact ⟨div_nonneg z (by positivity), (div_le_one (by positivity)).mpr
    ((amp_mass A B).trans (by linarith))⟩

/-- The left block of two Bells is the product of the endpoint blocks. -/
def tensor (M : Mat I) (N : Mat J) : Mat (I × J) :=
  Matrix.of fun p q => M p.1 q.1 * N p.2 q.2

theorem tensor_gram (A : Matrix I I ℂ) (C : Matrix J J ℂ) :
    tensor (gram A) (gram C) = gram (tensor A C) := by
  ext p q
  simp only [tensor, of_apply, gram_apply, Fintype.sum_prod_type, map_mul, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensor_mass (A : Mat I) (C : Mat J) : total (tensor A C) = total A * total C := by
  simp only [total, tensor, of_apply, Fintype.sum_prod_type, norm_mul, mul_pow]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)

theorem tensor_ok {M : Mat I} {N : Mat J} (a : BlockOK M) (b : BlockOK N) :
    BlockOK (tensor M N) := by
  obtain ⟨A,hA⟩ := factor a.positive
  obtain ⟨C,hC⟩ := factor b.positive
  change M = gram A at hA
  change N = gram C at hC
  have u := a.bound
  have v := b.bound
  rw [hA,gram_mass] at u
  rw [hC,gram_mass] at v
  rw [hA,hC,tensor_gram]
  refine ⟨posSemidef_conjTranspose_mul_self _, ?_⟩
  rw [gram_mass,tensor_mass]
  exact (mul_le_of_le_one_right (by unfold total; positivity) v).trans u

/-- Scale by the frozen satellite weight and by Bell normalization. -/
theorem bell_scaled (A : Matrix J I ℂ) (B : Matrix K I ℂ) {p : ℝ} (hp : 0 ≤ p) :
    bell (gram A) (gram B) * p = RingTensor.sq
      (fun jk => amplitude A B jk * (↑(Real.sqrt (p / Fintype.card I)) : ℂ)) := by
  rw [bell_gram]
  simp only [RingTensor.sq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_nonneg hp (Nat.cast_nonneg _)), ← Finset.sum_mul]
  ring

def pureBlock (u : I → ℂ) : Mat I := Matrix.of fun i j => conj (u i) * u j

omit [Fintype I] in
theorem pure_apply (u : I → ℂ) (i j : I) : pureBlock u i j = conj (u i) * u j := rfl

omit [Fintype I] in
theorem pure_diag (u : I → ℂ) (i : I) : (pureBlock u i i).re = ‖u i‖^2 := by
  rw [pure_apply, star_square, Complex.ofReal_re]

omit [Fintype I] in
theorem pure_gram (u : I → ℂ) :
    pureBlock u = gram (Matrix.of (fun (_ : Unit) (i : I) => u i)) := by
  ext i j
  simp [gram_apply, pure_apply]

theorem bell_pure (u v : I → ℂ) :
    bell (pureBlock u) (pureBlock v) =
      ‖(∑ i, u i * v i) * (↑(Real.sqrt (1 / (Fintype.card I : ℝ))) : ℂ)‖^2 := by
  rw [pure_gram, pure_gram, ← mul_one (bell _ _), bell_scaled _ _ zero_le_one]
  simp [RingTensor.sq, amplitude]

omit [Fintype I] [Fintype J] in
theorem tensor_pure (u : I → ℂ) (v : J → ℂ) :
    tensor (pureBlock u) (pureBlock v) = pureBlock (fun p : I × J => u p.1 * v p.2) := by
  ext p q
  simp only [tensor, Matrix.of_apply, pure_apply, map_mul]
  ring

end RingGram
