import Steadypart
import Wavesums
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/- **Relations between the parts of a solution.** The matter has finitely many levels and follows Schrödinger's equation in one classical wave (`Goes`). A relation is a list of finite sums of overtones, one for each level, such that the sum of these times the parts of the solution is zero (`Kills`). The change of a relation in time is again a relation (`kills_next`). There is a largest list of independent relations (`largest`). `Levelslaw` shows that for suitable matter this list is empty. -/
namespace Norelation
open Matrix Polynomial Steadypart Wavesums
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Energy and force together at one time. The wave has the frequency `f` and the strength `2 σ`. -/
noncomputable def total (h d : Matrix ι ι ℂ) (f σ t : ℝ) : Matrix ι ι ℂ := h + ((2 * σ * Real.cos (f * t) : ℝ) : ℂ) • d

/-- **Schrödinger's equation in a classical wave**, written for each level. -/
def Goes (h d : Matrix ι ι ℂ) (f σ : ℝ) (ψ : ℝ → ι → ℂ) : Prop := ∀ t i, HasDerivAt (fun t => ψ t i) (-Complex.I * (total h d f σ t *ᵥ ψ t) i) t

/-- **Nothing is conserved**: only numbers commute with the energy `h` and with the coupling `d`. -/
def Nothing (h d : Matrix ι ι ℂ) : Prop := ∀ A : Matrix ι ι ℂ, A * h = h * A → A * d = d * A → ∃ c : ℂ, A = c • 1

/-- Each number of the matrix changes at the given rate. -/
def Moves {m n : Type*} (A : ℝ → Matrix m n ℂ) (A' : Matrix m n ℂ) (t : ℝ) : Prop := ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t

theorem Moves.mul {m n l : Type*} [Fintype n] {A : ℝ → Matrix m n ℂ} {B : ℝ → Matrix n l ℂ} {A' : Matrix m n ℂ} {B' : Matrix n l ℂ} {t : ℝ} (a : Moves A A' t) (b : Moves B B' t) : Moves (fun t => A t * B t) (A' * B t + A t * B') t := fun i j => by
  have k := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (a i x).mul (b x j)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact k

theorem Moves.same {m n : Type*} {A : ℝ → Matrix m n ℂ} {A' B' : Matrix m n ℂ} {t : ℝ} (a : Moves A A' t) (b : Moves A B' t) : A' = B' := by
  ext i j
  exact (a i j).unique (b i j)

theorem Moves.turned {m n : Type*} {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ} (a : Moves A A' t) : Moves (fun t => (A t)ᴴ) A'ᴴ t := fun i j => (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (a j i))

variable {h d : Matrix ι ι ℂ} {f σ : ℝ} {ψ : ℝ → ι → ℂ} {T : Set ℝ}

/-- The sums of overtones `u` give a relation between the parts of `ψ`, at all times in `T`. -/
def Kills (T : Set ℝ) (ψ : ℝ → ι → ℂ) (u : ι → Sums f) : Prop := ∀ t ∈ T, ∑ i, (u i : ℝ → ℂ) t * ψ t i = 0

/-- The force as a sum of overtones. -/
noncomputable def entry (h d : Matrix ι ι ℂ) (f σ : ℝ) (i j : ι) : Sums f := algebraMap ℂ (Sums f) (h i j) + (⟨_, cos_mem f σ⟩ : Sums f) * algebraMap ℂ (Sums f) (d i j)

omit [Fintype ι] [DecidableEq ι] in
theorem entry_at (i j : ι) (t : ℝ) : (entry h d f σ i j : ℝ → ℂ) t = total h d f σ t i j := by
  simp [entry, total, Matrix.add_apply, Matrix.smul_apply]

omit [DecidableEq ι] in
/-- **The change of a relation is a relation.** -/
theorem kills_next (o : IsOpen T) (sol : Goes h d f σ ψ) {u : ι → Sums f} (k : Kills T ψ u) : ∃ v : ι → Sums f, Kills T ψ v ∧ ∀ t i, HasDerivAt (u i : ℝ → ℂ) ((v i : ℝ → ℂ) t + Complex.I * ∑ j, (u j : ℝ → ℂ) t * total h d f σ t j i) t := by
  choose u' hu using fun i => moves (u i)
  refine ⟨fun i => u' i - algebraMap ℂ (Sums f) Complex.I * ∑ j, u j * entry h d f σ j i, fun t ht => ?_, fun t i => (hu i t).congr_deriv ?_⟩
  · have a := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hu i t).mul (sol t i)
    have c := a.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem (o.mem_nhds ht) k))
    rw [← c]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Pi.sub_apply, Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, entry_at, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mulVec, dotProduct]
    have e : ∑ i, (Complex.I * ∑ j, (u j : ℝ → ℂ) t * total h d f σ t j i) * ψ t i = Complex.I * ∑ i, (u i : ℝ → ℂ) t * ∑ j, total h d f σ t i j * ψ t j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e, sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Pi.sub_apply, Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, entry_at]
    ring

/-- The relations `V` at one time. -/
noncomputable def now {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) (t : ℝ) : Matrix (Fin ρ) ι ℂ := V.map (at_time t)

/-- The table of products of the relations. -/
noncomputable def gram {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) : Matrix (Fin ρ) (Fin ρ) (Sums f) := V * (V.map bar)ᵀ

omit [Fintype ι] [DecidableEq ι] in
theorem now_bar {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) (t : ℝ) : (V.map bar)ᵀ.map (at_time t) = (now V t)ᴴ := by
  ext i j
  rfl

omit [DecidableEq ι] in
theorem gram_at {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) (t : ℝ) : (gram V).map (at_time t) = now V t * (now V t)ᴴ := by
  rw [gram, Matrix.map_mul, now_bar, now]

omit [DecidableEq ι] in
theorem det_at {ρ : ℕ} (V : Matrix (Fin ρ) ι (Sums f)) (t : ℝ) : ((gram V).det : ℝ → ℂ) t = (now V t * (now V t)ᴴ).det := by
  rw [← gram_at, ← at_time_apply, RingHom.map_det]
  rfl

omit [DecidableEq ι] in
/-- The rows are independent if the determinant is not zero, and the other way round. -/
theorem free {ρ : ℕ} (A : Matrix (Fin ρ) ι ℂ) : (A * Aᴴ).det ≠ 0 ↔ ∀ w : Fin ρ → ℂ, w ᵥ* A = 0 → w = 0 := by
  constructor
  · intro ne w hw
    by_contra w0
    exact ne (exists_vecMul_eq_zero_iff.mp ⟨w, w0, by rw [← vecMul_vecMul, hw, zero_vecMul]⟩)
  · intro hh z
    obtain ⟨w, w0, hw⟩ := exists_vecMul_eq_zero_iff.mpr z
    exact w0 (hh w ((vecMul_self_mul_conjTranspose_eq_zero A w).mp hw))

/-- There are `ρ` relations that are independent at some time. -/
def Some (T : Set ℝ) (ψ : ℝ → ι → ℂ) (f : ℝ) (ρ : ℕ) : Prop := ∃ V : Matrix (Fin ρ) ι (Sums f), (∀ r, Kills T ψ (V r)) ∧ ∃ t ∈ T, (now V t * (now V t)ᴴ).det ≠ 0

omit [DecidableEq ι] in
/-- **There is a largest list of independent relations.** At every time where it is independent, every relation is a mixture of the list. -/
theorem largest (ne : T.Nonempty) (ψ : ℝ → ι → ℂ) (f : ℝ) : ∃ (ρ : ℕ) (V : Matrix (Fin ρ) ι (Sums f)), (∀ r, Kills T ψ (V r)) ∧ (∃ t ∈ T, (now V t * (now V t)ᴴ).det ≠ 0) ∧
    ∀ u : ι → Sums f, Kills T ψ u → ∀ t ∈ T, (now V t * (now V t)ᴴ).det ≠ 0 → ∃ c : Fin ρ → ℂ, (fun i => (u i : ℝ → ℂ) t) = c ᵥ* now V t := by
  classical
  have bound : ∀ ρ, Some T ψ f ρ → ρ ≤ Fintype.card ι := fun ρ ⟨V, _, t, _, ht⟩ => by
    have inj : Function.Injective (now V t).vecMulLinear := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact (free _).mp ht
    have := LinearMap.finrank_le_finrank_of_injective inj
    simpa using this
  obtain ⟨t₁, ht₁⟩ := ne
  have start : Some T ψ f 0 := ⟨fun r => r.elim0, fun r => r.elim0, t₁, ht₁, by rw [det_fin_zero]; exact one_ne_zero⟩
  set ρ := Nat.findGreatest (Some T ψ f) (Fintype.card ι) with hρ
  obtain ⟨V, kv, t₀, mt₀, ht₀⟩ : Some T ψ f ρ := Nat.findGreatest_spec (Nat.zero_le _) start
  refine ⟨ρ, V, kv, ⟨t₀, mt₀, ht₀⟩, fun u ku t mt ht => ?_⟩
  by_contra no
  push_neg at no
  have more : Some T ψ f (ρ + 1) := by
    refine ⟨Matrix.of (Fin.cons u V), fun r => ?_, t, mt, (free _).mpr fun w hw => ?_⟩
    · refine Fin.cases ?_ (fun r => ?_) r
      · exact ku
      · exact kv r
    · have hw' : w 0 • (fun i => (u i : ℝ → ℂ) t) + (fun r => w r.succ) ᵥ* now V t = 0 := by
        rw [← hw]
        ext i
        simp [vecMul, dotProduct, Fin.sum_univ_succ, now]
      have w0 : w 0 = 0 := by
        by_contra w0
        refine no (-(w 0)⁻¹ • fun r => w r.succ) ?_
        have e : (fun i => (u i : ℝ → ℂ) t) = (w 0)⁻¹ • (w 0 • (fun i => (u i : ℝ → ℂ) t)) := by rw [smul_smul, inv_mul_cancel₀ w0, one_smul]
        rw [e, eq_neg_of_add_eq_zero_left hw', smul_vecMul, smul_neg, neg_smul]
      rw [w0, zero_smul, zero_add] at hw'
      have rest := (free _).mp ht _ hw'
      funext r
      refine Fin.cases w0 (fun r => ?_) r
      exact congrFun rest r
  have := Nat.le_findGreatest (bound _ more) more
  omega

#print axioms Moves.mul
#print axioms Moves.same
#print axioms Moves.turned
#print axioms entry_at
#print axioms kills_next
#print axioms now_bar
#print axioms gram_at
#print axioms det_at
#print axioms free
#print axioms largest
end Norelation
