import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- **Two lists of states with sharp energies.** An energy is changed by a bounded amount `H`. The states `b i` have the sharp energies `E i` before the change, and the states `e j` have the sharp energies `L j` after it. Both lists are complete. Each state gets the weight `exp (- β * energy)`. If `β * ‖H‖` is small, the two lists give nearly the same total weight, and nearly the same weight to every property that is defined by the first list. So if a set `G` of states of the first list has more than a share `ρ` of the weight, there is one state `e j` of the second list that is in this set with a chance of more than `ρ` (`heavy`). Nothing is said about which state it is. -/
namespace Twolists
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {B J : Type*}

/-- **A complete list of states.** They have the length one, each is perpendicular to the others, and every state is a sum of them up to any error. -/
structure Full (e : J → V) : Prop where
  ortho : Orthonormal ℂ e
  dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤

/-- What a finite part of the list leaves over is not longer than the state itself. -/
theorem left_small {e : J → V} (o : Orthonormal ℂ e) (t : Finset J) (x : V) : ‖x - ∑ j ∈ t, ⟪e j, x⟫_ℂ • e j‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  have p : ⟪∑ j ∈ t, ⟪e j, x⟫_ℂ • e j, x - ∑ j ∈ t, ⟪e j, x⟫_ℂ • e j⟫_ℂ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_left, inner_sub_right, o.inner_right_sum _ hj, sub_self, mul_zero]
  have q := norm_add_sq (𝕜 := ℂ) (∑ j ∈ t, ⟪e j, x⟫_ℂ • e j) (x - ∑ j ∈ t, ⟪e j, x⟫_ℂ • e j)
  rw [p, add_sub_cancel] at q
  simp only [map_zero, mul_zero, add_zero] at q
  nlinarith [sq_nonneg ‖∑ j ∈ t, ⟪e j, x⟫_ℂ • e j‖]

/-- Every state is the sum of its parts along a complete list. -/
theorem Full.parts {e : J → V} (h : Full e) (x : V) : HasSum (fun j => ⟪e j, x⟫_ℂ • e j) x := by
  classical
  refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
  have m : x ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure := by rw [h.dense]; trivial
  obtain ⟨y, hy, near⟩ := Metric.mem_closure_iff.mp m ε ε0
  obtain ⟨l, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hy
  refine ⟨l.support, fun t ht => ?_⟩
  have own : ∑ j ∈ t, ⟪e j, l.sum fun i a => a • e i⟫_ℂ • e j = l.sum fun i a => a • e i := by
    have s : (l.sum fun i a => a • e i) = ∑ i ∈ t, l i • e i := Finsupp.sum_of_support_subset l ht _ fun i _ => zero_smul _ _
    rw [s]
    exact Finset.sum_congr rfl fun j hj => by rw [h.ortho.inner_right_sum _ hj]
  have k := left_small h.ortho t (x - l.sum fun i a => a • e i)
  simp only [inner_sub_right, sub_smul, Finset.sum_sub_distrib] at k
  rw [own, sub_sub_sub_cancel_right] at k
  rw [dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at near
  exact k.trans_lt near

theorem Full.inner {e : J → V} (h : Full e) (y x : V) : HasSum (fun j => ⟪y, e j⟫_ℂ * ⟪e j, x⟫_ℂ) ⟪y, x⟫_ℂ := by
  have k := (h.parts x).mapL (innerSL ℂ y)
  simp only [innerSL_apply, inner_smul_right] at k
  simpa only [mul_comm] using k

/-- The chances of all states of a complete list add up to one. -/
theorem chances {e : J → V} (full : Full e) {x : V} (one : ‖x‖ = 1) : HasSum (fun j => ‖⟪x, e j⟫_ℂ‖ ^ 2) 1 := by
  have h := (full.inner x x).mapL Complex.reCLM
  rw [inner_self_eq_norm_sq_to_K, one] at h
  simp only [Complex.reCLM_apply] at h
  have k : ∀ j, (⟪x, e j⟫_ℂ * ⟪e j, x⟫_ℂ).re = ‖⟪x, e j⟫_ℂ‖ ^ 2 := fun j => by
    rw [← inner_conj_symm (e j) x, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [k] at h
  simpa using h

/-- The mean of `exp (- β a)` is at least `1 - β C`, if the mean of `a` is at most `C`. Here `a j` are differences of energies, and `y` is what the change of the energy makes of `x`. -/
theorem mean_exp {e : J → V} (full : Full e) {x y : V} (one : ‖x‖ = 1) {C β : ℝ} (hy : ‖y‖ ≤ C) (β0 : 0 ≤ β) {a : J → ℝ} (h : ∀ j, (a j : ℂ) * ⟪x, e j⟫_ℂ = ⟪y, e j⟫_ℂ) (sum : Summable fun j => Real.exp (-β * a j) * ‖⟪x, e j⟫_ℂ‖ ^ 2) : 1 - β * C ≤ ∑' j, Real.exp (-β * a j) * ‖⟪x, e j⟫_ℂ‖ ^ 2 := by
  have h1 := (full.inner y x).mapL Complex.reCLM
  have k : ∀ j, Complex.reCLM (⟪y, e j⟫_ℂ * ⟪e j, x⟫_ℂ) = a j * ‖⟪x, e j⟫_ℂ‖ ^ 2 := fun j => by
    rw [← h, ← inner_conj_symm (e j) x, mul_assoc, Complex.mul_conj, Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [k] at h1
  have h2 := (chances full one).sub (h1.mul_left β)
  have le : (⟪y, x⟫_ℂ).re ≤ C := (Complex.re_le_norm _).trans ((norm_inner_le_norm y x).trans (by rw [one, mul_one]; exact hy))
  have m := mul_le_mul_of_nonneg_left le β0
  refine le_trans ?_ (hasSum_le (fun j => ?_) h2 sum.hasSum)
  · rw [Complex.reCLM_apply]
    linarith
  · have := Real.add_one_le_exp (-β * a j)
    nlinarith [sq_nonneg ‖⟪x, e j⟫_ℂ‖]

/-- **There is a state with sharp energy after the change that has the property `G` with a chance of more than `ρ`.** The numbers are those of the comment at the top. `Z` is a bound for the total weight of the first list. -/
theorem heavy {b : B → V} (fullb : Full b) {e : J → V} (full : Full e) {E : B → ℝ} {L : J → ℝ} [CompleteSpace V] {H : V →L[ℂ] V} (sym : ContinuousLinearMap.adjoint H = H) {C β Z ρ : ℝ} (hC : ∀ v, ‖H v‖ ≤ C * ‖v‖) (h : ∀ i j, ((L j - E i : ℝ) : ℂ) * ⟪b i, e j⟫_ℂ = ⟪b i, H (e j)⟫_ℂ) (β0 : 0 ≤ β) (small : β * C < 1)
    (hZ : ∀ t : Finset B, ∑ i ∈ t, Real.exp (-β * E i) ≤ Z) (G : Finset B) (ρ0 : 0 ≤ ρ) (much : ρ * Z < (1 - β * C) ^ 2 * ∑ i ∈ G, Real.exp (-β * E i)) : ∃ j, ρ < ∑ i ∈ G, ‖⟪b i, e j⟫_ℂ‖ ^ 2 := by
  by_contra no
  push_neg at no
  have b1 : ∀ i, ‖b i‖ = 1 := fullb.ortho.1
  have e1 : ∀ j, ‖e j‖ = 1 := full.ortho.1
  have flip : ∀ i j, ‖⟪e j, b i⟫_ℂ‖ = ‖⟪b i, e j⟫_ℂ‖ := fun i j => norm_inner_symm _ _
  have q1 : ∀ i j, ‖⟪b i, e j⟫_ℂ‖ ^ 2 ≤ 1 := fun i j => pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans (by rw [b1, e1, one_mul]))
  have c0 : 0 < 1 - β * C := by linarith
  have sE : Summable fun i => Real.exp (-β * E i) := summable_of_sum_le (fun i => (Real.exp_pos _).le) hZ
  have sEq : ∀ j, Summable fun i => Real.exp (-β * E i) * ‖⟪b i, e j⟫_ℂ‖ ^ 2 := fun j => sE.of_nonneg_of_le (fun i => by positivity) fun i => mul_le_of_le_one_right (Real.exp_pos _).le (q1 i j)
  have split : ∀ x y z : ℝ, Real.exp (-β * (x - y)) * z = Real.exp (β * y) * (Real.exp (-β * x) * z) := fun x y z => by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have back : ∀ y z : ℝ, Real.exp (-β * y) * (Real.exp (β * y) * z) = z := fun y z => by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  -- the weight of a state after the change is made of weights before the change
  have A : ∀ j, (1 - β * C) * Real.exp (-β * L j) ≤ ∑' i, Real.exp (-β * E i) * ‖⟪b i, e j⟫_ℂ‖ ^ 2 := fun j => by
    have s : Summable fun i => Real.exp (-β * (E i - L j)) * ‖⟪e j, b i⟫_ℂ‖ ^ 2 := by
      simp only [split, flip]
      exact (sEq j).mul_left _
    have k := mean_exp fullb (y := -H (e j)) (C := C) (e1 j) (by rw [norm_neg]; simpa [e1 j] using hC (e j)) β0 (a := fun i => E i - L j) (fun i => by
      have := congrArg conj (h i j)
      rw [map_mul, inner_conj_symm, inner_conj_symm, Complex.conj_ofReal] at this
      rw [inner_neg_left, ← this]
      push_cast
      ring) s
    simp only [split, flip] at k
    rw [tsum_mul_left] at k
    have := mul_le_mul_of_nonneg_left k (Real.exp_pos (-β * L j)).le
    rwa [back, mul_comm] at this
  have W : ∀ t : Finset J, ∑ j ∈ t, Real.exp (-β * L j) ≤ Z / (1 - β * C) := fun t => by
    rw [le_div_iff₀ c0, mul_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ => A j).trans ?_
    rw [← Summable.tsum_finsetSum fun j _ => sEq j]
    refine le_trans (Summable.tsum_le_tsum (fun i => ?_) (summable_sum fun j _ => sEq j) sE) (sE.tsum_le_of_sum_le hZ)
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (sum_le_hasSum t (fun j _ => sq_nonneg _) (chances full (b1 i)))
  have sL : Summable fun j => Real.exp (-β * L j) := summable_of_sum_le (fun i => (Real.exp_pos _).le) W
  have sLq : ∀ i, Summable fun j => Real.exp (-β * L j) * ‖⟪b i, e j⟫_ℂ‖ ^ 2 := fun i => sL.of_nonneg_of_le (fun j => by positivity) fun j => mul_le_of_le_one_right (Real.exp_pos _).le (q1 i j)
  have D : ∀ i, (1 - β * C) * Real.exp (-β * E i) ≤ ∑' j, Real.exp (-β * L j) * ‖⟪b i, e j⟫_ℂ‖ ^ 2 := fun i => by
    have s : Summable fun j => Real.exp (-β * (L j - E i)) * ‖⟪b i, e j⟫_ℂ‖ ^ 2 := by
      simp only [split]
      exact (sLq i).mul_left _
    have k := mean_exp full (y := H (b i)) (C := C) (b1 i) (by simpa [b1 i] using hC (b i)) β0 (a := fun j => L j - E i) (fun j => by
      rw [h, ← ContinuousLinearMap.adjoint_inner_left, sym]) s
    simp only [split] at k
    rw [tsum_mul_left] at k
    have := mul_le_mul_of_nonneg_left k (Real.exp_pos (-β * E i)).le
    rwa [back, mul_comm] at this
  have last : (1 - β * C) * ∑ i ∈ G, Real.exp (-β * E i) ≤ ρ * (Z / (1 - β * C)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => D i).trans ?_
    rw [← Summable.tsum_finsetSum fun i _ => sLq i]
    refine (Summable.tsum_le_tsum (fun j => ?_) (summable_sum fun i _ => sLq i) (sL.mul_left ρ)).trans ?_
    · rw [← Finset.mul_sum, mul_comm ρ]
      exact mul_le_mul_of_nonneg_left (no j) (Real.exp_pos _).le
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (sL.tsum_le_of_sum_le W) ρ0
  rw [← mul_div_assoc, le_div_iff₀ c0] at last
  linarith

#print axioms left_small
#print axioms Full.parts
#print axioms Full.inner
#print axioms chances
#print axioms mean_exp
#print axioms heavy
end Twolists
