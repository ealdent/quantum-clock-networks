import Formal.ClockPointerBias

/-!
The two explicit local switches independently saturate the fixed
Hamiltonian bound. Both inputs begin fair, even if the later
comparison holds one or both settings fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Token Circle OrderBell EdgeBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

theorem marginals (p t : Ket Bool) :
    marginal (product p t) true = prob p true ∧
    marginal (transpose (product p t)) true = prob t true := by
  simp only [marginal,transpose,product,← mul_sum,← sum_mul,prob_sum,mul_one,one_mul,and_self]

theorem product_total (p t : Ket Bool) : ∑ k, ∑ l, product p t k l = 1 := by
  simp only [product,← mul_sum,prob_sum,mul_one]

variable {i : ZMod n} {v : Directions} {r s : Ket Bool} {w : Book n q}
variable (e : (n:ZMod q) ≠ 0)
include e

theorem unavoidable (i : ZMod n) (v : Directions) (r s : Ket Bool) (d : total w = 1) :
    bias (marginal (settings w) true) + bias (marginal (transpose (settings w)) true)
      ≤ excess i v e r s w := by
  have h (k l) : 0 ≤ settings w k l :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => nonnegative _
  rw [split_total] at d
  refine le_trans ?_ (lower w (protocol i v) (ringLaw e) r s)
  exact add_le_add (marginal_fee _ h d)
    (marginal_fee _ (fun k l => h l k) (sum_comm.trans d))

theorem evaluates {p t : Ket Bool} (d : steady i v p t r s w) (a : clean p) (b : clean t) :
    excess i v e r s w = bias (prob p true) + bias (prob t true) := by
  obtain ⟨u,h,g,rfl⟩ := (classification _ _ _ _ _ _ e _).mp d
  have k := (classification i v fair fair r s e _).mpr ⟨u,h,g,rfl⟩
  rw [attainable _ _ _ _ _ _ a b,← paired]
  exact (optimal e k (product p t) (fun _ _ =>
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (product_total p t)).2.2.1

theorem biases (i : ZMod n) (v : Directions) (r s : Ket Bool)
    {x y : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) :
    IsLeast {z | ∃ u, total u = 1 ∧ marginal (settings u) true = x ∧
      marginal (transpose (settings u)) true = y ∧ excess i v e r s u = z} (bias x + bias y) := by
  obtain ⟨z,t⟩ := exists_state i v (coin x a b) (coin y c d) r s e
  have f : settings z = product (coin x a b) (coin y c d) :=
    funext fun _ => funext fun _ => weights e t _ _
  refine ⟨⟨z,t.1,?_,?_,?_⟩,?_⟩
  · rw [f,(marginals ..).1,loaded]
  · rw [f,(marginals ..).2,loaded]
  · rw [evaluates e t (coin_clean x a b) (coin_clean y c d),loaded,loaded]
  rintro _ ⟨u,h,j,k,rfl⟩
  rw [← j,← k]
  exact unavoidable e i v r s h

theorem switches (d : steady i v fair fair r s w) (k l : Bool) :
    excess i v e r s (setFirst k w (protocol i v).A) = 1/2 ∧
    excess i v e r s (setSecond l w (protocol i v).B) = 1/2 ∧
    excess i v e r s (controlled i v w k l) = 1 := by
  have a : clean fair := coin_clean (1/2) (by norm_num) (by norm_num)
  rw [evaluates e (first_setting e d k) (clamp_clean _) a,
    evaluates e (second_setting e d l) a (clamp_clean _),
    evaluates e (implements e d k l).1 (clamp_clean _) (clamp_clean _),
    clamp_cost,clamp_cost,fair_cost]
  norm_num

end ClockNetwork.Notebook
