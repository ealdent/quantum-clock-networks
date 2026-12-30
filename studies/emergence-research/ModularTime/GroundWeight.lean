import ModularTime.Extrapolate

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

def matching (x : I → ℝ) (c d : I → ℂ) (b : ℝ) :=
  ∀ k : ℕ, k < Fintype.card I →
   ∑ i, (conj (d i) * c i) * (x i : ℂ)^k = b * (0:ℂ)^k

def population (c : I → ℂ) (i : I) := ‖c i‖^2

variable {x : I → ℝ} {b : ℝ} {c d : I → ℂ}

theorem card_nonzero (p : Function.Injective x) (l : ∀ i, 0 < x i)
    (i : I) : card x i ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j w =>
    div_ne_zero (l j).ne' (sub_ne_zero.mpr (p.ne (mem_erase.mp w).1))

theorem projections (p : Function.Injective x) (m : matching x c d b) (i : I) :
    conj (d i) * c i = ↑(b * card x i) := by
  have r : moments x (fun j => (conj (d j) * c j).re) b := by
    intro k a
    have h := congrArg Complex.re (m k a)
    simp only [Complex.re_sum,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero] at h
    simpa [← Complex.ofReal_zero,← Complex.ofReal_pow] using h
  have u : moments x (fun j => (conj (d j) * c j).im) 0 := by
    intro k a
    have h := congrArg Complex.im (m k a)
    simp only [Complex.im_sum,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,add_zero,zero_add] at h
    simpa [← Complex.ofReal_zero,← Complex.ofReal_pow] using h
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact (interpolated p).mp r i
  rw [Complex.ofReal_im]
  simpa only [zero_mul] using (interpolated p).mp u i

theorem weights (p : Function.Injective x) (m : matching x c d b) (i : I) :
    population d i * population c i = b^2 * card x i^2 := by
  have r := congrArg (fun z : ℂ => ‖z‖^2) (projections p m i)
  simpa [population,norm_mul,mul_pow,Complex.norm_real] using r

theorem positive_weights (p : Function.Injective x) (l : ∀ i, 0 < x i)
    (k : b ≠ 0) (m : matching x c d b) (i : I) :
    0 < population d i := by
  have r : 0 < population d i * population c i := by
    rw [weights p m]
    exact mul_pos (sq_pos_of_ne_zero k) (sq_pos_of_ne_zero (card_nonzero p l i))
  exact pos_of_mul_pos_left r (sq_nonneg _)

theorem ratio (p : Function.Injective x) (l : ∀ i, 0 < x i)
    (k : b ≠ 0) (m : matching x c d b) (n : ∑ i, population c i = 1) :
    b^2 * cost x (population d) = 1 := by
  rw [← n,cost,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_div_assoc,← weights p m,mul_div_cancel_left₀ _ (positive_weights p l k m i).ne']

end ModularTime.Krylov
end
