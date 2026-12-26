import ClockFlow.BellTest

/-! Singlet monogamy. No tensor factorization of the field's
spacelike algebras is used. -/
noncomputable section
namespace ClockFlow.Broadcast
open Finset Module
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [DecidableEq D]
variable {R U V : Block D E} {P Q : End ℝ E} {r : ℝ}

variable {J : Type*} [Fintype J]

theorem all_pairs (w : J → E) (p : ∀ i j, i ≠ j →
    inner ℝ (w i) (w j) ≤ r*(‖w i‖^2+‖w j‖^2)/2) :
    ‖∑ i, w i‖^2 ≤ (1+((Fintype.card J:ℝ)-1)*r)*∑ i, ‖w i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum]
  have q (i j : J) : inner ℝ (w i) (w j) ≤
      r/2*‖w i‖^2 + r/2*‖w j‖^2 + if i=j then (1-r)*‖w i‖^2 else 0 := by
    split
    · subst j
      rw [real_inner_self_eq_norm_sq]
      exact le_of_eq (by ring)
    linarith [p i j (by assumption)]
  apply (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => q i j).trans
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,mem_univ,if_true,
    ← mul_sum]
  exact le_of_eq (by ring)

theorem frame_bound (w : J → E) (x : E) (u : ‖x‖=1)
    (q : ∀ i, inner ℝ x (w i)=‖w i‖^2)
    (p : ∀ i j, i ≠ j → inner ℝ (w i) (w j) ≤ r*(‖w i‖^2+‖w j‖^2)/2)
    (z : r ∈ Set.Icc (0:ℝ) 1) :
    ∑ i, ‖w i‖^2 ≤ 1+((Fintype.card J:ℝ)-1)*r := by
  have e := real_inner_le_norm x (∑ i, w i)
  rw [u,one_mul,inner_sum] at e
  simp_rw [q] at e
  have t := pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) e 2
  have j : 0 ≤ 1+((Fintype.card J:ℝ)-1)*r := by
    nlinarith [z.2,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) z.1]
  nlinarith [t.trans (all_pairs w p)]

theorem monogamy [Nonempty D] (W : J → Block D E)
    (a : ∀ i, Apart R (W i)) (b : ∀ i j, i ≠ j → Apart (W i) (W j))
    (x : E) (u : ‖x‖=1) :
    ∑ i, ‖test R (W i) x‖^2 ≤ 1+((Fintype.card J:ℝ)-1)*(Fintype.card D:ℝ)⁻¹ := by
  have j : 1 ≤ (Fintype.card D:ℝ) := by exact_mod_cast Fintype.card_pos
  apply frame_bound _ x u (fun i => (project (a i)).value _)
  · exact fun i k n => pair (project (a i)) (project (a k)) (overlap (a i) (a k) (b i k n))
      (by positivity) x
  exact ⟨by positivity,inv_le_one_of_one_le₀ j⟩

end ClockFlow.Broadcast
