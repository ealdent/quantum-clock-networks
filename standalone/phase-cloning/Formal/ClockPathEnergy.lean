import Formal.ClockLaplacian

/-!
A path bound for finite complex graph Laplacians. An increasing path
uses each undirected edge at most once. Its squared endpoint difference
is at most the number of steps times the total kinetic energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Laplacian

variable {X : Type} [Fintype X]

omit [Fintype X] in
section
inductive Path (L : X → X → Prop) (r : X → ℕ) (o : X) : X → Prop
  | start : Path L r o o
  | step {x y} : Path L r o x → L y x → r y = r x + 1 → Path L r o y

theorem extend_bound (u v : ℂ) (e k : ℝ) (n : 0 ≤ e) (p : 0 ≤ k)
    (h : Complex.normSq u ≤ k * e) :
    Complex.normSq (u+v) ≤ (k+1) * (e + Complex.normSq v) := by
  rcases p.eq_or_lt with z|z
  · subst k
    rw [zero_mul] at h
    have q := Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))
    rw [q,zero_add,zero_add,one_mul]; exact le_add_of_nonneg_left n
  have a := Complex.normSq_nonneg (u - (k:ℂ)*v)
  rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_ofReal,map_mul,
    Complex.conj_ofReal,mul_left_comm,Complex.re_ofReal_mul] at a
  rw [Complex.normSq_add]
  apply le_of_mul_le_mul_left _ z
  linear_combination (k+1)*h + a

end

variable (L : X → X → Prop) (r : X → ℕ) (u : X → ℂ)

def part (m : ℕ) (x y : X) :=
  if r y < r x ∧ r x ≤ m then edge L u x y else 0

def budget (m : ℕ) := ∑ x, ∑ y, part L r u m x y

theorem budget_nn (m : ℕ) : 0 ≤ budget L r u m :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by
    unfold part; split <;> [exact edge_nn _ _ _ _; exact le_rfl]

theorem next_budget {x y : X} (h : L y x) (a : r y = r x + 1) :
    budget L r u (r x) + Complex.normSq (u y - u x) ≤ budget L r u (r y) := by
  have mono (i j : X) : 0 ≤ part L r u (r y) i j - part L r u (r x) i j := by
    unfold part
    split_ifs <;> first | exact sub_nonneg.mpr le_rfl | exact sub_nonneg.mpr (edge_nn ..) | omega
  rw [add_comm,← le_sub_iff_add_le,budget,budget,← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ j,
    (part L r u (r y) i j - part L r u (r x) i j))
      (fun i _ => sum_nonneg fun j _ => mono i j) (mem_univ y))
  refine le_trans ?_ (single_le_sum (fun j _ => mono y j) (mem_univ x))
  rw [part,if_pos ⟨by omega,le_rfl⟩,part,if_neg (by omega),edge,if_pos h,sub_zero]

theorem fits (sym : ∀ x y, L x y → L y x) (m : ℕ) :
    budget L r u m ≤ (∑ i, ∑ j, edge L u i j) / 2 := by
  rw [le_div_iff₀ (by norm_num),mul_two,budget]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have e : edge L u j i = edge L u i j := by
    by_cases p : L i j
    · rw [edge,edge,if_pos p,if_pos (sym _ _ p),← neg_sub,Complex.normSq_neg]
    simp [edge,p,mt (sym j i) p]
  rw [part,part,e]
  split_ifs <;> first | omega | simp [edge_nn]

theorem path_bound {o x : X} (sym : ∀ x y, L x y → L y x) (p : Path L r o x) :
    Complex.normSq (u x-u o) ≤ (r x:ℝ) * ((∑ i, ∑ j, edge L u i j)/2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fits L r u sym (r x)) (Nat.cast_nonneg _))
  induction p with
  | start =>
    rw [sub_self,map_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (budget_nn ..)
  | @step x y _ h k ih =>
    have e : (r y:ℝ) = r x + (1:ℝ) := by exact_mod_cast k
    have z := extend_bound (u x-u o) (u y-u x) _ _ (budget_nn L r u (r x)) (Nat.cast_nonneg _) ih
    rw [show u x-u o+(u y-u x) = u y-u o by ring,← e] at z
    exact z.trans (mul_le_mul_of_nonneg_left (next_budget L r u h k) (Nat.cast_nonneg _))

end ClockNetwork.Laplacian
