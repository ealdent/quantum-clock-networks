import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Gram

/- Which divisions keep the constraint without interaction, and what they
   do to the physical vector. Operators on clock and rest are matrices
   on pairs of levels, clock level first. A division is the first one
   moved by a unitary `W`. If the constraint is still a sum of a clock
   part and a part of the rest, with the same spectra, then `W` is a
   unitary that commutes with the constraint followed by separate
   changes of basis of clock and rest. Separate changes of basis commute
   with the constraint exactly when each commutes with the energy of its
   own part. The unitaries that commute with the constraint carry any
   physical vector of length one to any other. -/
namespace Splits
open Matrix
open scoped Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The constraint without interaction: clock energy plus energy of the
    rest. -/
def constraint (Hc : Matrix I I ℂ) (Hr : Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  Hc ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ Hr

/-- Hermitian matrices with the same spectrum differ by a unitary change
    of basis. -/
theorem similar {n : Type*} [Fintype n] [DecidableEq n] (H K : Matrix n n ℂ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (h : H.charpoly = K.charpoly) :
    ∃ U ∈ unitaryGroup n ℂ, U * H * star U = K := by
  have ev : hH.eigenvalues = hK.eigenvalues := (hH.eigenvalues_eq_eigenvalues_iff hK).mpr h
  refine ⟨(hK.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ),
    mul_mem hK.eigenvectorUnitary.2 (unitary.star_mem hH.eigenvectorUnitary.2), ?_⟩
  calc _ = (hK.eigenvectorUnitary : Matrix n n ℂ) *
        (star (hH.eigenvectorUnitary : Matrix n n ℂ) * H * (hH.eigenvectorUnitary : Matrix n n ℂ)) *
        star (hK.eigenvectorUnitary : Matrix n n ℂ) := by
        simp only [Matrix.star_mul, star_star, Matrix.mul_assoc]
    _ = K := by
        rw [hH.star_mul_self_mul_eq_diagonal, ev]
        exact hK.spectral_theorem.symm

/-- **Lemma 1, first part.** Let the constraint, seen from a division
    moved by the unitary `W`, again be a sum of a clock part `g` and a
    part `h` of the rest, with the spectra of the first division. Then
    `W` is a unitary `M` that commutes with the constraint, followed by
    separate changes of basis of clock and rest. -/
theorem admissible (Hc g : Matrix I I ℂ) (Hr h : Matrix J J ℂ)
    (hHc : Hc.IsHermitian) (hg : g.IsHermitian) (hHr : Hr.IsHermitian) (hh : h.IsHermitian)
    (sc : g.charpoly = Hc.charpoly) (sr : h.charpoly = Hr.charpoly)
    (W : Matrix (I × J) (I × J) ℂ) (hW : W ∈ unitaryGroup (I × J) ℂ)
    (e : star W * constraint Hc Hr * W = constraint g h) :
    ∃ u ∈ unitaryGroup I ℂ, ∃ v ∈ unitaryGroup J ℂ, ∃ M ∈ unitaryGroup (I × J) ℂ,
      W = M * (u ⊗ₖ v) ∧ constraint Hc Hr * M = M * constraint Hc Hr := by
  obtain ⟨u, hu, eu⟩ := similar g Hc hg hHc sc
  obtain ⟨v, hv, ev⟩ := similar h Hr hh hHr sr
  have huv : u ⊗ₖ v ∈ unitaryGroup (I × J) ℂ := kronecker_mem_unitary hu hv
  have conj : (u ⊗ₖ v) * constraint g h * star (u ⊗ₖ v) = constraint Hc Hr := by
    unfold constraint
    rw [star_eq_conjTranspose, conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, ← star_eq_conjTranspose, ← star_eq_conjTranspose, eu, ev,
      mem_unitaryGroup_iff.mp hu, mem_unitaryGroup_iff.mp hv]
  have hM : W * star (u ⊗ₖ v) ∈ unitaryGroup (I × J) ℂ := mul_mem hW (unitary.star_mem huv)
  refine ⟨u, hu, v, hv, W * star (u ⊗ₖ v), hM, ?_, ?_⟩
  · rw [Matrix.mul_assoc, mem_unitaryGroup_iff'.mp huv, Matrix.mul_one]
  · have fixed : star (W * star (u ⊗ₖ v)) * constraint Hc Hr * (W * star (u ⊗ₖ v))
        = constraint Hc Hr := by
      rw [Matrix.star_mul, star_star]
      calc _ = (u ⊗ₖ v) * (star W * constraint Hc Hr * W) * star (u ⊗ₖ v) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [e, conj]
    calc constraint Hc Hr * (W * star (u ⊗ₖ v))
        = (W * star (u ⊗ₖ v)) * star (W * star (u ⊗ₖ v)) * constraint Hc Hr *
          (W * star (u ⊗ₖ v)) := by rw [mem_unitaryGroup_iff.mp hM, Matrix.one_mul]
      _ = (W * star (u ⊗ₖ v)) * (star (W * star (u ⊗ₖ v)) * constraint Hc Hr *
          (W * star (u ⊗ₖ v))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [fixed]

/-- The other direction: a unitary that commutes with the constraint
    leaves it as it is, so the division it gives is again without
    interaction, with the same two parts. -/
theorem admissible_of_commutes (Hc : Matrix I I ℂ) (Hr : Matrix J J ℂ)
    (M : Matrix (I × J) (I × J) ℂ) (hM : M ∈ unitaryGroup (I × J) ℂ)
    (c : constraint Hc Hr * M = M * constraint Hc Hr) :
    star M * constraint Hc Hr * M = constraint Hc Hr := by
  rw [Matrix.mul_assoc, c, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp hM, Matrix.one_mul]

/-- **Lemma 1, second part.** Separate changes of basis of clock and
    rest commute with the constraint exactly when each commutes with the
    energy of its own part. -/
theorem product_iff [Nonempty I] [Nonempty J] (Hc u : Matrix I I ℂ) (Hr v : Matrix J J ℂ)
    (hu : u ∈ unitaryGroup I ℂ) (hv : v ∈ unitaryGroup J ℂ) :
    constraint Hc Hr * (u ⊗ₖ v) = (u ⊗ₖ v) * constraint Hc Hr
      ↔ Hc * u = u * Hc ∧ Hr * v = v * Hr := by
  have uu : star u * u = 1 := mem_unitaryGroup_iff'.mp hu
  have vv : star v * v = 1 := mem_unitaryGroup_iff'.mp hv
  constructor
  · intro hyp
    have key : (star u * Hc * u) ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ (star v * Hr * v)
        = Hc ⊗ₖ (1 : Matrix J J ℂ) + (1 : Matrix I I ℂ) ⊗ₖ Hr := by
      have z := congrArg (fun Z => (star u ⊗ₖ star v) * Z) hyp
      simp only [constraint, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, ← Matrix.mul_assoc, uu, vv] at z
      exact z
    have ent : ∀ i i' j j',
        ((star u * Hc * u) i i' - Hc i i') * (if j = j' then 1 else 0)
          + (if i = i' then 1 else 0) * ((star v * Hr * v) j j' - Hr j j') = 0 := by
      intro i i' j j'
      have z := congrFun (congrFun key (i, j)) (i', j')
      simp only [add_apply, kroneckerMap_apply, one_apply] at z
      linear_combination z
    have offX : ∀ i i', i ≠ i' → (star u * Hc * u) i i' = Hc i i' := by
      intro i i' hi
      have z := ent i i' (Classical.arbitrary J) (Classical.arbitrary J)
      simp only [if_true, if_neg hi, mul_one, zero_mul, add_zero] at z
      exact sub_eq_zero.mp z
    have offY : ∀ j j', j ≠ j' → (star v * Hr * v) j j' = Hr j j' := by
      intro j j' hj
      have z := ent (Classical.arbitrary I) (Classical.arbitrary I) j j'
      simp only [if_true, if_neg hj, mul_zero, one_mul, zero_add] at z
      exact sub_eq_zero.mp z
    have dia : ∀ i j, ((star u * Hc * u) i i - Hc i i) + ((star v * Hr * v) j j - Hr j j) = 0 := by
      intro i j
      have z := ent i i j j
      simpa using z
    have trX : ∑ i, ((star u * Hc * u) i i - Hc i i) = 0 := by
      have t : (star u * Hc * u).trace = Hc.trace := by
        rw [trace_mul_comm, ← Matrix.mul_assoc, mem_unitaryGroup_iff.mp hu, Matrix.one_mul]
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr t
    have Y0 : ∀ j, (star v * Hr * v) j j - Hr j j = 0 := by
      intro j
      have s : ∑ i : I, ((star u * Hc * u) i i - Hc i i)
          = ∑ _i : I, -((star v * Hr * v) j j - Hr j j) :=
        Finset.sum_congr rfl fun i _ => eq_neg_of_add_eq_zero_left (dia i j)
      rw [trX, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
      have c : ((Fintype.card I : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact neg_eq_zero.mp ((mul_eq_zero.mp s.symm).resolve_left c)
    have X0 : ∀ i, (star u * Hc * u) i i - Hc i i = 0 := by
      intro i
      have z := dia i (Classical.arbitrary J)
      rw [Y0, add_zero] at z
      exact z
    have eX : star u * Hc * u = Hc := by
      ext i i'
      by_cases hi : i = i'
      · subst hi
        exact sub_eq_zero.mp (X0 i)
      · exact offX i i' hi
    have eY : star v * Hr * v = Hr := by
      ext j j'
      by_cases hj : j = j'
      · subst hj
        exact sub_eq_zero.mp (Y0 j)
      · exact offY j j' hj
    constructor
    · calc Hc * u = (u * star u) * Hc * u := by rw [mem_unitaryGroup_iff.mp hu, Matrix.one_mul]
        _ = u * (star u * Hc * u) := by simp only [Matrix.mul_assoc]
        _ = u * Hc := by rw [eX]
    · calc Hr * v = (v * star v) * Hr * v := by rw [mem_unitaryGroup_iff.mp hv, Matrix.one_mul]
        _ = v * (star v * Hr * v) := by simp only [Matrix.mul_assoc]
        _ = v * Hr := by rw [eY]
  · rintro ⟨h1, h2⟩
    unfold constraint
    rw [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, h1, h2]

omit [DecidableEq I] [DecidableEq J] in
/-- Separate changes of basis of clock and rest act on the matrix of
    coefficients of a vector from the two sides. -/
theorem coefficients (u : Matrix I I ℂ) (v : Matrix J J ℂ) (Ψ : Matrix I J ℂ) :
    (u ⊗ₖ v) *ᵥ vec Ψᵀ = vec (u * Ψ * vᵀ)ᵀ := by
  rw [kronecker_mulVec_vec, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- The constraint acts on the matrix of coefficients by the clock
    energy on one side and the energy of the rest on the other. -/
theorem constraint_coefficients (Hc : Matrix I I ℂ) (Hr : Matrix J J ℂ) (Ψ : Matrix I J ℂ) :
    constraint Hc Hr *ᵥ vec Ψᵀ = vec (Hc * Ψ + Ψ * Hrᵀ)ᵀ := by
  rw [constraint, add_mulVec, coefficients, coefficients, transpose_one, Matrix.mul_one,
    Matrix.one_mul, transpose_add, vec_add]

omit [Fintype I] [Fintype J] in
/-- With energies that are diagonal the constraint is diagonal: it adds
    the two energies of a pair of levels. -/
theorem constraint_diagonal (a : I → ℂ) (b : J → ℂ) :
    constraint (diagonal a) (diagonal b) = diagonal fun k : I × J => a k.1 + b k.2 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [constraint, kroneckerMap_apply, hi, hj]

/-- **Every physical vector is reached.** For a constraint that is
    diagonal, a unitary that commutes with it carries any physical vector
    of length one to any other. -/
theorem reach {K : Type*} [Fintype K] [DecidableEq K] (E : K → ℝ) (x y : K → ℂ)
    (hx : diagonal (fun k => (E k : ℂ)) *ᵥ x = 0) (hy : diagonal (fun k => (E k : ℂ)) *ᵥ y = 0)
    (nx : star x ⬝ᵥ x = 1) (ny : star y ⬝ᵥ y = 1) :
    ∃ M ∈ unitaryGroup K ℂ,
      diagonal (fun k => (E k : ℂ)) * M = M * diagonal (fun k => (E k : ℂ)) ∧ M *ᵥ x = y := by
  classical
  have support : ∀ w : K → ℂ, diagonal (fun k => (E k : ℂ)) *ᵥ w = 0 → ∀ k, E k ≠ 0 → w k = 0 := by
    intro w hw k hk
    have z := congrFun hw k
    rw [mulVec_diagonal] at z
    exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast hk)
  let col : (K → ℂ) → Matrix K (Option {k // E k ≠ 0}) ℂ := fun w =>
    of fun l r => r.elim (w l) fun k => if l = (k : K) then 1 else 0
  have gram : ∀ w : K → ℂ, (∀ k, E k ≠ 0 → w k = 0) → star w ⬝ᵥ w = 1 →
      (col w)ᴴ * col w = 1 := by
    intro w sw nw
    have nw' : ∑ l, star (w l) * w l = 1 := nw
    ext r r'
    simp only [mul_apply, conjTranspose_apply, col, of_apply, one_apply]
    rcases r with _ | k <;> rcases r' with _ | k'
    · simpa using nw'
    · simp [sw k'.1 k'.2]
    · simp [sw k.1 k.2]
    · simp [Subtype.ext_iff, eq_comm]
  obtain ⟨U, hU, e⟩ := Gram.left (col y) (col x)
    (by rw [gram y (support y hy) ny, gram x (support x hx) nx])
  have cols : ∀ l k : K, E k ≠ 0 → U l k = if l = k then 1 else 0 := by
    intro l k hk
    have z := congrFun (congrFun e l) (some ⟨k, hk⟩)
    simp only [col, mul_apply, of_apply, Option.elim_some] at z
    simpa using z.symm
  refine ⟨U, hU, ?_, ?_⟩
  · ext l k
    simp only [diagonal_mul, mul_diagonal]
    by_cases hk : E k = 0
    · by_cases hl : E l = 0
      · rw [hk, hl]
        simp
      · have z := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) l) k
        have lk : l ≠ k := fun h => hl (h ▸ hk)
        simp only [mul_apply, star_apply, one_apply, if_neg lk] at z
        have z' : U l k = 0 := by
          rw [← z]
          simp [cols _ l hl]
        rw [z', hk]
        simp
    · rw [cols l k hk]
      split_ifs with h
      · rw [h]
        ring
      · simp
  · ext l
    have z := congrFun (congrFun e l) none
    simp only [col, mul_apply, of_apply, Option.elim_none] at z
    simpa [mulVec, dotProduct] using z.symm

/-- The same for a clock and a rest whose energies are diagonal. -/
theorem reach_pairs (a : I → ℝ) (b : J → ℝ) (x y : I × J → ℂ)
    (hx : constraint (diagonal fun i => (a i : ℂ)) (diagonal fun j => (b j : ℂ)) *ᵥ x = 0)
    (hy : constraint (diagonal fun i => (a i : ℂ)) (diagonal fun j => (b j : ℂ)) *ᵥ y = 0)
    (nx : star x ⬝ᵥ x = 1) (ny : star y ⬝ᵥ y = 1) :
    ∃ M ∈ unitaryGroup (I × J) ℂ,
      constraint (diagonal fun i => (a i : ℂ)) (diagonal fun j => (b j : ℂ)) * M
        = M * constraint (diagonal fun i => (a i : ℂ)) (diagonal fun j => (b j : ℂ))
      ∧ M *ᵥ x = y := by
  have e : constraint (diagonal fun i => (a i : ℂ)) (diagonal fun j => (b j : ℂ))
      = diagonal fun k : I × J => ((a k.1 + b k.2 : ℝ) : ℂ) := by
    rw [constraint_diagonal]
    congr 1
    funext k
    rw [Complex.ofReal_add]
  rw [e] at hx hy
  obtain ⟨M, hM, c, m⟩ := reach (fun k : I × J => a k.1 + b k.2) x y hx hy nx ny
  refine ⟨M, hM, ?_, m⟩
  rw [e]
  exact c

#print axioms similar
#print axioms admissible
#print axioms admissible_of_commutes
#print axioms product_iff
#print axioms coefficients
#print axioms constraint_coefficients
#print axioms constraint_diagonal
#print axioms reach
#print axioms reach_pairs
end Splits
