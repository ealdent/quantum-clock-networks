import Levelslaw
import Onehistory

/- **The course of the matter in one wave fixes its own law**, written for operators on any space of finitely many dimensions. `Sharp` and `Nothing` are the two conditions on the matter. A coupling whose values are all different is sharp (`simple`). `one_law` is the theorem of `Levelslaw` for operators. -/
namespace Levelscourse
open ContinuousLinearMap Mustturn
open scoped InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **No nilpotent quantity is conserved by `d`.** If `A` commutes with `d` and `A` times `A` is zero, then `A` is zero. For a coupling `d` this says that no two states of its basis belong to the same value of `d` (`simple`). -/
def Sharp (d : W →L[ℂ] W) : Prop := ∀ A : W →L[ℂ] W, A * d = d * A → A * A = 0 → A = 0

/-- **Nothing is conserved by `h` and `d` together**: only numbers commute with both. -/
def Nothing (h d : W →L[ℂ] W) : Prop := ∀ A : W →L[ℂ] W, A * h = h * A → A * d = d * A → ∃ c : ℂ, A = c • 1

/-- A coupling whose values are all different is sharp. -/
theorem simple {κ : Type*} [Fintype κ] (b : Module.Basis κ ℂ W) {x : κ → ℂ} (diff : Function.Injective x) {d : W →L[ℂ] W} (hd : ∀ k, d (b k) = x k • b k) : Sharp d := fun A com sq => by
  have own : ∀ k, ∃ c : ℂ, A (b k) = c • b k := fun k => by
    have e : d (A (b k)) = x k • A (b k) := by
      have := congrArg (fun B : W →L[ℂ] W => B (b k)) com
      simp only [ContinuousLinearMap.mul_apply, hd, map_smul] at this
      exact this.symm
    refine ⟨b.repr (A (b k)) k, b.repr.injective (Finsupp.ext fun j => ?_)⟩
    have r : ∀ v, b.repr (d v) j = x j * b.repr v j := fun v => by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, hd, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
      rw [Finset.sum_eq_single j (fun i _ ne => by rw [Finsupp.single_eq_of_ne ne.symm]; ring) (fun no => absurd (Finset.mem_univ j) no), Finsupp.single_eq_same]
      ring
    have k1 := r (A (b k))
    rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul] at k1
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
    by_cases jk : j = k
    · rw [jk, Finsupp.single_eq_same, mul_one]
    · rw [Finsupp.single_eq_of_ne jk, mul_zero]
      have : (x k - x j) * b.repr (A (b k)) j = 0 := by linear_combination k1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr fun z => jk (diff z).symm)
  refine ContinuousLinearMap.coe_injective (b.ext fun k => ?_)
  obtain ⟨c, hc⟩ := own k
  have s := congrArg (fun B : W →L[ℂ] W => B (b k)) sq
  simp only [ContinuousLinearMap.mul_apply, hc, map_smul, ContinuousLinearMap.zero_apply, smul_smul] at s
  have c0 : c = 0 := mul_self_eq_zero.mp ((smul_eq_zero.mp s).resolve_right (b.ne_zero k))
  rw [ContinuousLinearMap.coe_coe, hc, c0, zero_smul]
  rfl

/-- The matrix of an operator. -/
noncomputable def mat (A : W →L[ℂ] W) : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ := LinearMap.toMatrix (stdOrthonormalBasis ℂ W).toBasis (stdOrthonormalBasis ℂ W).toBasis (A : W →ₗ[ℂ] W)

theorem mat_mul (A B : W →L[ℂ] W) : mat (A * B) = mat A * mat B := LinearMap.toMatrix_comp _ (stdOrthonormalBasis ℂ W).toBasis _ _ _

theorem mat_inj {A B : W →L[ℂ] W} (e : mat A = mat B) : A = B := ContinuousLinearMap.coe_injective ((LinearMap.toMatrix _ _).injective e)

theorem mat_onto (X : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ) : ∃ A : W →L[ℂ] W, mat A = X :=
  ⟨LinearMap.toContinuousLinearMap (Matrix.toLin (stdOrthonormalBasis ℂ W).toBasis (stdOrthonormalBasis ℂ W).toBasis X), by rw [mat, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix_toLin]⟩

theorem mat_add (A B : W →L[ℂ] W) : mat (A + B) = mat A + mat B := by rw [mat, ContinuousLinearMap.coe_add, map_add]; rfl

theorem mat_smul (c : ℂ) (A : W →L[ℂ] W) : mat (c • A) = c • mat A := by rw [mat, ContinuousLinearMap.coe_smul, map_smul]; rfl

theorem mat_zero : mat (0 : W →L[ℂ] W) = 0 := by rw [mat, ContinuousLinearMap.coe_zero, map_zero]

theorem mat_one : mat (1 : W →L[ℂ] W) = 1 := LinearMap.toMatrix_id _

theorem mat_self {A : W →L[ℂ] W} (self : adjoint A = A) : (mat A).conjTranspose = mat A := by
  ext i j
  have e : ∀ i j, mat A i j = ⟪stdOrthonormalBasis ℂ W i, A (stdOrthonormalBasis ℂ W j)⟫_ℂ := fun i j => by
    rw [mat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  rw [Matrix.conjTranspose_apply, e, e, Complex.star_def, inner_conj_symm, ← adjoint_inner_right, self]

/-- The parts of a state. -/
noncomputable def parts (v : W) : Fin (Module.finrank ℂ W) → ℂ := (stdOrthonormalBasis ℂ W).toBasis.repr v

theorem parts_mul (A : W →L[ℂ] W) (v : W) : Matrix.mulVec (mat A) (parts v) = parts (A v) := LinearMap.toMatrix_mulVec_repr _ _ _ _

theorem parts_zero {v : W} (z : parts v = 0) : v = 0 := by
  refine (stdOrthonormalBasis ℂ W).toBasis.repr.injective (Finsupp.ext fun i => ?_)
  rw [map_zero]
  exact congrFun z i

variable {h d : W →L[ℂ] W} {f σ : ℝ} {ψ : ℝ → W}

theorem goes (sol : Solves h d f σ ψ) : Norelation.Goes (mat h) (mat d) f σ fun t => parts (ψ t) := fun t i => by
  have e : ∀ v : W, parts v i = innerSL ℂ (stdOrthonormalBasis ℂ W i) v := fun v => by
    rw [parts, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  have k := (hasDerivAt_const t (stdOrthonormalBasis ℂ W i)).inner ℂ (sol t)
  have tot : Norelation.total (mat h) (mat d) f σ t = mat (total h d f σ t) := by rw [Norelation.total, total, mat_add, mat_smul]
  rw [tot, parts_mul, e, funext fun t => e (ψ t)]
  refine k.congr_deriv ?_
  rw [inner_zero_left, add_zero, inner_smul_right]
  rfl

/-- **One law, for operators.** The matter has finitely many levels and the energy `h`. It feels one wave by the quantity `d`. Let `M` and `D` be the differences between a second law and this one. If both laws give the course `ψ` for a short time, then `M` and `D` are zero. -/
theorem one_law (self : adjoint h = h) (sym : adjoint d = d) (f0 : f ≠ 0) (σ0 : σ ≠ 0) (sharp : Sharp d) (free : Nothing h d) (sol : Solves h d f σ ψ) {T : Set ℝ} (oT : IsOpen T) (neT : T.Nonempty) (some : ∀ t ∈ T, ψ t ≠ 0) {M D : W →L[ℂ] W} (rel : ∀ t ∈ T, M (ψ t) + ((2 * Real.cos (f * t) : ℝ) : ℂ) • D (ψ t) = 0) : M = 0 ∧ D = 0 := by
  have k := Levelslaw.one_law (h := mat h) (d := mat d) (M := mat M) (D := mat D) f0 σ0 (mat_self self) (mat_self sym) (fun X com sq => ?_) (fun X c1 c2 => ?_) (goes sol) oT neT (fun t ht z => some t ht (parts_zero z)) fun t ht => ?_
  · exact ⟨mat_inj (k.1.trans mat_zero.symm), mat_inj (k.2.trans mat_zero.symm)⟩
  · obtain ⟨A, rfl⟩ := mat_onto X
    rw [sharp A (mat_inj (by rw [mat_mul, mat_mul, com])) (mat_inj (by rw [mat_mul, sq, mat_zero])), mat_zero]
  · obtain ⟨A, rfl⟩ := mat_onto X
    obtain ⟨c, hc⟩ := free A (mat_inj (by rw [mat_mul, mat_mul, c1])) (mat_inj (by rw [mat_mul, mat_mul, c2]))
    exact ⟨c, by rw [hc, mat_smul, mat_one]⟩
  · have e := rel t ht
    rw [← mat_smul, ← mat_add, parts_mul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, e]
    funext i
    simp [parts]

#print axioms simple
#print axioms mat_mul
#print axioms mat_inj
#print axioms mat_onto
#print axioms mat_add
#print axioms mat_smul
#print axioms mat_zero
#print axioms mat_one
#print axioms mat_self
#print axioms parts_mul
#print axioms parts_zero
#print axioms goes
#print axioms one_law
end Levelscourse
