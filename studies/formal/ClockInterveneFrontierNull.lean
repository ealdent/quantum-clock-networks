import Formal.ClockInterveneFrontierExchange
import Formal.ClockInterveneFrontierUpper

/-! A positive effect supported on equal local readings and bounded on basis inputs controls every stationary product, even mixed ones with arbitrary degeneracies in their total energies. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype A] [Fintype B] {h : A → ℝ} {k : B → ℝ} {α : ℝ}
variable {R E : Table (Joint A B)}

def pairs (h : A → ℝ) (k : B → ℝ) :=
  univ.filter (fun p : Duo (Joint A B) => compatible h k p.1 p.2)

theorem pay_once (s : State R) (f : Duo (Joint A B) → Joint A B)
    (i : Set.InjOn f ↑(pairs h k)) :
    (∑ p ∈ pairs h k, (R (f p) (f p)).re) ≤ 1 := by
  change (∑ p ∈ pairs h k, (fun x => (R x x).re) (f p)) ≤ 1
  rw [← sum_image (f := fun x => (R x x).re) i]
  have g := congrArg Complex.re s.one
  rw [total,re_sum,one_re] at g
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun z _ _ => PairTest.diagonal _ s.gram z)).trans_eq g

theorem total_mass (p : Function.Injective h) (q : Function.Injective k)
    (s : State R) (c : crossed R) : (∑ t ∈ pairs h k, ‖R t.1 t.2‖) ≤ 1 := by
  have g (t : Duo (Joint A B)) (m : t ∈ pairs h k) : compatible h k t.1 t.2 :=
    (mem_filter.mp m).2
  have u := pay_once (h := h) (k := k) s (fun t => mix t.1 t.2) (by
    intro v a w b e
    have r := recover p q (g v a) (g w b) e
    exact Prod.ext r.1 r.2)
  have v := pay_once (h := h) (k := k) s (fun t => mix t.2 t.1) (by
    intro v a w b e
    have r := recover p q (reverse (g v a)) (reverse (g w b)) e
    exact Prod.ext r.2 r.1)
  have a := sum_le_sum (s := pairs h k) fun t _ => c t.1 t.2
  rw [← mul_sum,sum_add_distrib] at a
  linarith

theorem restricted (s : Menu.quiet (grid h k) R) (d : supported (sumLaw h k) E) :
    (weight R E).re = ∑ t ∈ pairs h k, (R t.1 t.2 * E t.2 t.1).re := by
  have u : (weight R E).re = ∑ t : Duo (Joint A B), (R t.1 t.2 * E t.2 t.1).re := by
    simp only [weight,re_sum,Fintype.sum_prod_type]
  rw [u]
  symm
  apply sum_subset (subset_univ _)
  intro t _ m
  by_cases a : sameShell (sumLaw h k) t.2 t.1
  · have b : h t.1.1.1 + h t.1.2.1 ≠ h t.2.1.1 + h t.2.2.1 :=
      fun z => m (mem_filter.mpr ⟨mem_univ _,symmetric a,z⟩)
    rw [s t.1 t.2 b,zero_mul,zero_re]
  rw [d t.2 t.1 a,mul_zero,zero_re]

theorem null_bound (p : Function.Injective h) (q : Function.Injective k)
    (n : 0 ≤ α) (e : Positive E) (d : supported (sumLaw h k) E) (b : diagonalLimit α E)
    (s : State R) (w : Menu.quiet (grid h k) R) (c : crossed R) :
    (weight R E).re ≤ α := by
  rw [restricted w d]
  have a (i j : Joint A B) : ‖E i j‖ ≤ α := by
    linarith [entry_bound e i j,b i,b j]
  refine le_trans (b := ∑ t ∈ pairs h k, ‖R t.1 t.2‖ * α) ?_ ?_
  · refine sum_le_sum fun t _ => (re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (a _ _) (norm_nonneg _)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (total_mass p q s c) n).trans_eq (one_mul _)

theorem safe (p : Function.Injective h) (q : Function.Injective k)
    (n : 0 ≤ α) (e : Positive E) (d : supported (sumLaw h k) E) (b : diagonalLimit α E) :
    controls h k α E := by
  rintro S ⟨s,u,y⟩
  exact null_bound p q n e d b s (Menu.product_quiet (grid h k) u y) (product_bound u)
end Frontier

end ClockNetwork.Intervene.Visibility
