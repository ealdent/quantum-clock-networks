import ClockFlow.FluxEquivalence
import ClockFlow.FluxOptimum

/-! Empty energy levels impose exact equalities even at arbitrarily
small nonzero scale. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Finset
variable {I : Type*} [Fintype I] {p E : I → ℝ} {A : Edge I}

theorem empty_row (b : Budget (fun i => 2*p i) A) {i : I}
    (z : p i = 0) (j : I) : A i j = 0 := by
  have t := (single_le_sum (f := fun j => |A i j|)
    (fun _ _ => abs_nonneg _) (mem_univ j)).trans (b i)
  change |A i j| ≤ 2*p i at t
  rw [z,mul_zero,abs_nonpos_iff] at t
  exact t

theorem one_empty (h : Skew A) {i : I} (z : p i = 0) :
    Feasible p A ↔ Budget (fun j => 2*p j) (fun j k => curl A i j k) := by
  constructor
  · rintro ⟨g,b⟩
    have t : (fun j k => curl A i j k) = residual A g := by
      funext j k
      have u := empty_row b z j
      have v := empty_row b z k
      unfold residual at u v ⊢
      rw [curl,h i k]
      linarith
    rw [t]
    exact b
  intro b
  refine ⟨fun j => A i j,?_⟩
  have t : residual A (fun j => A i j) = fun j k => curl A i j k := by
    funext j k
    rw [residual,curl,h i k]
    ring
  rw [t]
  exact b

theorem forced_equal {t : ℝ} (n : t ≠ 0) (f : Feasible p (scale t (area p E)))
    {i j k : I} (u : p i = 0) (v : p j = 0) (live : p k ≠ 0) : E i = E j := by
  have l := (one_empty (scaled_skew (area_skew p E) t) u).mp f
  have d := empty_row l v k
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show t*p k*(E i - E j) = 0 from ?_)).resolve_left
    (mul_ne_zero n live)
  simp only [curl,scale,area,u,v] at d
  linear_combination d

theorem small {B : Edge I} (r : ∀ i, 0 ≤ p i)
    (v : ∀ i, p i = 0 → ∀ j, B i j = 0) :
    ∃ t : ℝ, 0 < t ∧ Budget (fun i => 2*p i) (scale t B) := by
  let w (i : I) := ∑ j, |B i j|
  let d := 1 + ∑ i, w i / p i
  have a (i : I) : 0 ≤ w i := sum_nonneg fun _ _ => abs_nonneg _
  have b (i : I) : 0 ≤ w i / p i := div_nonneg (a i) (r i)
  have u : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => b i)
  refine ⟨1/d,by positivity,fun i => ?_⟩
  have c : w i / p i ≤ d := by
    exact le_add_of_nonneg_of_le zero_le_one
      (single_le_sum (fun j _ => b j) (mem_univ i))
  rcases (r i).eq_or_lt with z|s
  · simp [scale,v i z.symm,z.symm]
  simp only [scale,abs_mul,abs_of_pos (by positivity : 0 < 1/d),← mul_sum]
  change 1/d*w i ≤ 2*p i
  rw [one_div,inv_mul_le_iff₀ u]
  nlinarith [(div_le_iff₀ s).mp c]

end ClockFlow.Flux.Record
