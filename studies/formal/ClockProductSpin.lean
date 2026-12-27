import Formal.ClockMatchingRule

/-!
A pure product input cannot give nonconstant relative dynamics when
it passes the common-tick test. This statement requires purity. It
does not exclude relational motion in separable mixtures.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

variable {A D : Type} [Fintype A] [Fintype D]

open scoped ComplexConjugate

def tensor (a : A → ℂ) (b : D → ℂ) : Spin A D := fun s => a s.1 * b s.2

variable (l : Gate A) (r : Gate D) (a : A → ℂ) (b : D → ℂ)

omit [Fintype D] in
theorem one_side : first l (tensor a b) = tensor (l.apply a) b := by
  funext i; simp only [first,Gate.apply,tensor,sum_mul,mul_assoc]

omit [Fintype A] in
theorem other_side : second r (tensor a b) = tensor a (r.apply b) := by
  funext i; simp only [second,Gate.apply,tensor,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem own_axes (unit : weight (tensor a b) = 1) (h : Matched l r (tensor a b)) :
    (∃ c : ℂ, evolve l r 1 0 (tensor a b) = fun s => c * tensor a b s) ∧
    (∃ c : ℂ, evolve l r 0 1 (tensor a b) = fun s => c * tensor a b s) := by
  obtain ⟨c,d,h⟩ := h
  have w : ∃ s, tensor a b s ≠ 0 := by
    by_contra! u; simp [weight,u] at unit
  obtain ⟨⟨i,j⟩,ne⟩ := w
  change first l (second r (tensor a b)) = _ at h
  rw [other_side,one_side] at h
  have g (k m) : l.apply a k * r.apply b m = c * (a k * b m) := congrFun h (k,m)
  have n : l.apply a i * r.apply b j ≠ 0 :=
    (g i j).trans_ne (mul_ne_zero (fun e => by simp [e] at d) ne)
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp n
  constructor
  · refine ⟨c * b j / r.apply b j,?_⟩
    change first l (tensor a b) = _
    rw [one_side]; funext s
    simp only [tensor,div_mul_eq_mul_div,eq_div_iff q]
    linear_combination b s.2 * (g s.1 j)
  refine ⟨c * a i / l.apply a i,?_⟩
  change second r (tensor a b) = _
  rw [other_side]; funext s
  simp only [tensor,div_mul_eq_mul_div,eq_div_iff p]
  linear_combination a s.1 * (g i s.2)

theorem same_ray (unit : weight (tensor a b) = 1) (h : Matched l r (tensor a b))
    (i j : ℕ) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      evolve l r i j (tensor a b) = fun s => c * tensor a b s := by
  obtain ⟨⟨u,p⟩,⟨v,q⟩⟩ := own_axes l r a b unit h
  have k : evolve l r i j (tensor a b) = fun s => u^i * v^j * tensor a b s := by
    induction i with
    | zero =>
      induction j with
      | zero => simp [evolve]
      | succ j ih =>
        rw [show evolve l r 0 (j+1) (tensor a b) =
          evolve l r 0 j (evolve l r 0 1 (tensor a b)) from combine l r _ 0 j 0 1,q,evolve_scale,ih]
        funext s; dsimp; ring
    | succ i ih =>
      rw [show evolve l r (i+1) j (tensor a b) =
        evolve l r i j (evolve l r 1 0 (tensor a b)) from combine l r _ i j 1 0,p,evolve_scale,ih]
      funext s; dsimp; ring
  have t := evolve_norm l r i j (tensor a b)
  rw [k,weight_scale,unit,mul_one] at t
  exact ⟨_,t,k⟩

theorem product_static (unit : weight (tensor a b) = 1) (h : Matched l r (tensor a b))
    (i j : ℕ) (s t : A × D) :
    evolve l r i j (tensor a b) s * conj (evolve l r i j (tensor a b) t) =
      tensor a b s * conj (tensor a b t) := by
  obtain ⟨c,u,e⟩ := same_ray l r a b unit h i j
  have k : c * conj c = 1 := by rw [Complex.mul_conj,u,Complex.ofReal_one]
  simp only [e,map_mul]
  linear_combination tensor a b s * conj (tensor a b t) * k

end ClockNetwork.Hands
