import Formal.ClockSelectorMoves

/-!
The static selector. Half the squared difference test gives
unit edge weight on the allowed path. Each term separately
commutes with the uncoupled energy if the two cell modes are
degenerate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y)

def selector (m : ℕ) : Operator (ArraySpace m Y) :=
  (∑ i, (leakage C i).square) +
  (∑ i, ∑ j, (forbid C i j).square) +
  (1/2:ℂ) • (∑ i, (move C i).square)

def loss (u : ArraySpace m Y → ℂ) :=
  (∑ i, (leakage C i).cost u) +
  (∑ i, ∑ j, (forbid C i j).cost u) +
  (1/2:ℝ) * (∑ i, (move C i).cost u)

variable (F : Operator Y) (s : SymmetricOp F)
    (e : ℝ) (p : ∀ b, Eigen F e (C.vec b))
include s p

theorem each_conserves (i j : Fin m) :
    (leakage C i).Conserves (copies F (Fin m)) ∧
    (forbid C i j).Conserves (copies F (Fin m)) ∧
    (move C i).Conserves (copies F (Fin m)) := by
  obtain ⟨a,b,c⟩ := distinguished F s C e p
  have k (r : Fin m) (x : Bool) : (checkBit C r x).Conserves (copies F (Fin m)) :=
    cell_keeps _ _ _ _ (b x)
  have g (q : Fin m → Prop) (x : Bool) : (guardAt C q x).Conserves (copies F (Fin m)) := by
    rw [guardAt]
    split
    · exact k _ _
    exact ⟨Commute.one_left _,Commute.one_left _⟩
  have l := (Commute.one_left _).sub_left (conserves F _ i a)
  refine ⟨⟨l,l⟩,?_,?_⟩
  · rw [forbid]
    split
    · exact Test.keeps _ _ _ (k _ _) (k _ _)
    exact ⟨Commute.zero_left _,Commute.zero_left _⟩
  exact Test.keeps _ _ _ (Test.keeps _ _ _ (g _ _) (g _ _)) (cell_keeps _ _ _ _ c)

theorem conserved (m : ℕ) : Commute (selector C m) (copies F (Fin m)) := by
  unfold selector
  refine Commute.add_left (Commute.add_left ?_ ?_) (Commute.smul_left ?_ _)
  · exact Commute.sum_left _ _ _ fun i _ =>
      Test.compatible _ _ (each_conserves C F s e p i i).1
  · exact Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
      Test.compatible _ _ (each_conserves C F s e p i j).2.1
  exact Commute.sum_left _ _ _ fun i _ =>
    Test.compatible _ _ (each_conserves C F s e p i i).2.2

omit s p

open scoped ComplexConjugate
theorem dot_sum_r {I : Type} [Fintype I] (u : Y → ℂ) (v : I → Y → ℂ) :
    dot u (∑ i, v i) = ∑ i, dot u (v i) := by
  simp only [dot,Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem selector_form (u v : ArraySpace m Y → ℂ) :
    dot u (selector C m v) =
    (∑ i, dot ((leakage C i).act u) ((leakage C i).act v)) +
    (∑ i, ∑ j, dot ((forbid C i j).act u) ((forbid C i j).act v)) +
    (1/2:ℂ) * (∑ i, dot ((move C i).act u) ((move C i).act v)) := by
  simp only [selector,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    dot_add_r,dot_scale_r,dot_sum_r,Test.form]

theorem selector_sym (m : ℕ) : SymmetricOp (selector C m) := by
  intro u v
  rw [← dual v (selector C m u),selector_form,selector_form]
  simp only [map_add,map_mul,map_sum,map_div₀,map_one,map_ofNat,dual]

theorem expectation (u : ArraySpace m Y → ℂ) : dot u (selector C m u) = (loss C u:ℂ) := by
  simp only [selector_form,dot_self,loss,Test.cost,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

theorem positive (u : ArraySpace m Y → ℂ) : 0 ≤ loss C u :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => Test.nonneg ..)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Test.nonneg ..))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Test.nonneg ..))

end ClockNetwork.Selection
