import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Spectrum

/- **Normal modes of any finite set of waves that are coupled.** There are finitely many places. At the place `i` a wave has a height `ψ i` and a speed `p i`. The energy of the heights is any square form `Q`, and the energy of the speeds is the sum of `a i (p i) ^ 2`. The file finds modes with frequencies `ω k`, and numbers `X` and `Y` that translate the real and the imaginary parts of the modes into heights and speeds. Then the energy is the sum of the squares of the modes with the weights `ω k`, and Hamilton's equations keep their form. -/
namespace Tuning
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **There are such modes.** -/
theorem modes {a : ι → ℝ} (a0 : ∀ i, 0 < a i) {Q : Matrix ι ι ℝ} (sym : ∀ i j, Q i j = Q j i) (big : ∀ x : ι → ℝ, ∑ i, a i * x i ^ 2 ≤ ∑ i, ∑ j, Q i j * x i * x j) :
    ∃ (ω : ι → ℝ) (X Y : ι → ι → ℝ), (∀ k, 0 < ω k) ∧ (∀ i j, ∑ k, X j k * Y i k = if i = j then -(a j)⁻¹ else 0) ∧
      (∀ x y : ι → ℝ, ∑ i, ∑ j, Q i j * (∑ k, X i k * x k) * (∑ k, X j k * y k) = ∑ k, ω k * (x k * y k)) ∧
      (∀ x y : ι → ℝ, ∑ i, a i * ((∑ k, Y i k * x k) * (∑ k, Y i k * y k)) = ∑ k, ω k * (x k * y k)) := by
  let s : ι → ℝ := fun i => √(a i)
  have s0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (a0 i)
  have ss : ∀ i, s i * s i = a i := fun i => Real.mul_self_sqrt (a0 i).le
  let S : Matrix ι ι ℝ := Matrix.of fun i j => Q i j / (s i * s j)
  have hS : S.IsHermitian := by
    ext i j
    show star (Q j i / (s j * s i)) = Q i j / (s i * s j)
    rw [star_trivial, sym j i, mul_comm (s j)]
  let u : ι → ι → ℝ := fun i k => hS.eigenvectorBasis k i
  let l : ι → ℝ := hS.eigenvalues
  -- the columns are at right angles to each other, and so are the rows
  have col : ∀ k m, ∑ i, u i k * u i m = if k = m then 1 else 0 := fun k m => by
    have h := orthonormal_iff_ite.mp hS.eigenvectorBasis.orthonormal k m
    rw [← h, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have row : ∀ i j, ∑ k, u i k * u j k = if i = j then 1 else 0 := fun i j => by
    have h1 : (Matrix.of u)ᵀ * Matrix.of u = 1 := by
      ext k m
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact col k m
    have h2 := congrFun (congrFun (mul_eq_one_comm.mp h1) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h2
    exact h2
  have eig : ∀ i k, ∑ j, S i j * u j k = l k * u i k := fun i k => by
    have h := congrFun (hS.mulVec_eigenvectorBasis k) i
    exact h
  have l1 : ∀ k, 1 ≤ l k := fun k => by
    have b := big fun i => u i k / s i
    have e1 : ∑ i, a i * (u i k / s i) ^ 2 = 1 := by
      have c := col k k
      rw [if_pos rfl] at c
      rw [← c]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ss i]
      have := (s0 i).ne'
      field_simp
    have e2 : ∑ i, ∑ j, Q i j * (u i k / s i) * (u j k / s j) = l k := by
      have c := col k k
      rw [if_pos rfl] at c
      calc _ = ∑ i, u i k * ∑ j, S i j * u j k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            show _ = u i k * (Q i j / (s i * s j) * u j k)
            have := (s0 i).ne'
            have := (s0 j).ne'
            field_simp
        _ = l k * ∑ i, u i k * u i k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [eig]; ring
        _ = l k := by rw [c, mul_one]
    rwa [e1, e2] at b
  let q : ι → ℝ := fun k => √(√(l k))
  have q0 : ∀ k, 0 < q k := fun k => Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (one_pos.trans_le (l1 k)))
  have qq : ∀ k, (q k) ^ 4 = l k := fun k => by
    have h1 : q k ^ 2 = √(l k) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : √(l k) ^ 2 = l k := Real.sq_sqrt (zero_le_one.trans (l1 k))
    calc q k ^ 4 = (q k ^ 2) ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  refine ⟨fun k => q k ^ 2, fun i k => u i k / (q k * s i), fun i k => -(u i k * q k / s i), fun k => pow_pos (q0 k) 2, fun i j => ?_, fun x y => ?_, fun x y => ?_⟩
  · have r := row j i
    have e : ∑ k, u j k / (q k * s j) * -(u i k * q k / s i) = -(∑ k, u j k * u i k) / (s i * s j) := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := (q0 k).ne'
      have := (s0 i).ne'
      have := (s0 j).ne'
      field_simp
    rw [e, r]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, ss, neg_div, one_div]
    · rw [if_neg (Ne.symm h), if_neg h, neg_zero, zero_div]
  · let c : ι → ℝ := fun k => x k / q k
    let d : ι → ℝ := fun k => y k / q k
    have h1 : ∀ i, ∑ k, u i k / (q k * s i) * x k = (∑ k, u i k * c k) / s i := fun i => by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      show _ = u i k * (x k / q k) / s i
      have := (q0 k).ne'
      have := (s0 i).ne'
      field_simp
    have h2 : ∀ i, ∑ k, u i k / (q k * s i) * y k = (∑ k, u i k * d k) / s i := fun i => by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      show _ = u i k * (y k / q k) / s i
      have := (q0 k).ne'
      have := (s0 i).ne'
      field_simp
    simp only [h1, h2]
    have h3 : ∀ i, ∑ j, Q i j * ((∑ k, u i k * c k) / s i) * ((∑ k, u j k * d k) / s j) = (∑ k, u i k * c k) * ∑ m, l m * u i m * d m := fun i => by
      have e : ∀ j, Q i j * ((∑ k, u i k * c k) / s i) * ((∑ k, u j k * d k) / s j) = (∑ k, u i k * c k) * ∑ m, S i j * u j m * d m := fun j => by
        have : ∑ m, S i j * u j m * d m = S i j * ∑ k, u j k * d k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
        rw [this]
        show _ = _ * (Q i j / (s i * s j) * _)
        have := (s0 i).ne'
        have := (s0 j).ne'
        field_simp
      simp only [e]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_mul, eig]
    simp only [h3, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have h4 : ∀ m, ∑ i, u i k * c k * (l m * u i m * d m) = if k = m then c k * l k * d k else 0 := fun m => by
      have e : ∑ i, u i k * c k * (l m * u i m * d m) = (c k * l m * d m) * ∑ i, u i k * u i m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, col]
      by_cases h : k = m
      · subst h; rw [if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    simp only [h4, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    show x k / q k * l k * (y k / q k) = _
    rw [← qq]
    have := (q0 k).ne'
    field_simp
  · let c : ι → ℝ := fun k => q k * x k
    let d : ι → ℝ := fun k => q k * y k
    have h1 : ∀ i, ∑ k, -(u i k * q k / s i) * x k = -(∑ k, u i k * c k) / s i := fun i => by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by show _ = -(u i k * (q k * x k) / s i); ring
    have h2 : ∀ i, ∑ k, -(u i k * q k / s i) * y k = -(∑ k, u i k * d k) / s i := fun i => by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by show _ = -(u i k * (q k * y k) / s i); ring
    have h3 : ∀ i, a i * (-(∑ k, u i k * c k) / s i * (-(∑ k, u i k * d k) / s i)) = (∑ k, u i k * c k) * ∑ k, u i k * d k := fun i => by
      rw [← ss i]
      have := (s0 i).ne'
      field_simp
    simp only [h1, h2, h3, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have h4 : ∀ m, ∑ i, u i k * c k * (u i m * d m) = if k = m then c k * d k else 0 := fun m => by
      have e : ∑ i, u i k * c k * (u i m * d m) = (c k * d m) * ∑ i, u i k * u i m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, col]
      by_cases h : k = m
      · subst h; rw [if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    simp only [h4, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    show q k * x k * (q k * y k) = _
    ring

#print axioms modes
end Tuning
