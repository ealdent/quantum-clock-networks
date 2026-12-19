import Formal.ClockRotations
import Formal.ClockFidelity

/-!
Energy form for directed edges with gates. Each listed edge contributes
a squared norm. In the associated Hermitian matrix the conjugate term
supplies the reverse transition. The input register need not be classical.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

variable {A D : Type} [Fintype A] [Fintype D]

open scoped ComplexConjugate
open Readout

variable {X I : Type} [Fintype X] [Fintype I]

def power (v : X → Spin A D) := ∑ x, weight (v x)

def form (P : X → ℝ) (E : X → X → I → Prop) (U : I → Spin A D → Spin A D)
    (v : X → Spin A D) :=
  (∑ x, P x * weight (v x)) +
  (∑ x, ∑ y, ∑ i, if E x y i then weight (v y - U i (v x)) else 0)

variable (P : X → ℝ) (E : X → X → I → Prop) (U : I → Spin A D → Spin A D)

omit [Fintype A] [Fintype D] [Fintype X] [Fintype I] in
theorem positive {Y : Type} [Fintype Y] (u : Y → ℂ) : 0 ≤ weight u :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype A] [Fintype D] [Fintype X] [Fintype I] in
theorem trivial_iff {Y : Type} [Fintype Y] (u : Y → ℂ) : weight u = 0 ↔ u = 0 := by
  constructor
  · intro e; funext y
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun y => Complex.normSq (u y)) (fun _ _ => Complex.normSq_nonneg _)).mp e _ (mem_univ y))
  rintro rfl; simp [weight]

theorem nonnegative (p : ∀ x, 0 ≤ P x) (v : X → Spin A D) : 0 ≤ form P E U v :=
  add_nonneg (sum_nonneg fun _ _ => mul_nonneg (p _) (positive _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split <;> [exact positive _; exact le_rfl])

theorem conditions (p : ∀ x, 0 ≤ P x) (v : X → Spin A D) :
    form P E U v = 0 ↔
      (∀ x, P x ≠ 0 → v x = 0) ∧ (∀ x y i, E x y i → v y = U i (v x)) := by
  let m (x y i) := if E x y i then weight (v y - U i (v x)) else 0
  have z (x) (_ : x ∈ univ) : 0 ≤ P x * weight (v x) := mul_nonneg (p _) (positive _)
  have a (x y i) (_ : i ∈ univ) : 0 ≤ m x y i := by
    unfold m; split <;> [exact positive _; exact le_rfl]
  have b (x y) (_ : y ∈ univ) : 0 ≤ ∑ i, m x y i := sum_nonneg (a x y)
  have c (x) (_ : x ∈ univ) : 0 ≤ ∑ y, ∑ i, m x y i := sum_nonneg (b x)
  change (∑ x, P x * weight (v x)) + (∑ x, ∑ y, ∑ i, m x y i) = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (sum_nonneg z) (sum_nonneg c),
    sum_eq_zero_iff_of_nonneg z,sum_eq_zero_iff_of_nonneg c]
  simp only [mem_univ,forall_const]
  refine and_congr (forall_congr' fun x => ?_) (forall_congr' fun x => ?_)
  · rw [mul_eq_zero,trivial_iff]; tauto
  rw [sum_eq_zero_iff_of_nonneg (b x)]
  simp only [mem_univ,forall_const]
  refine forall_congr' fun y => ?_
  rw [sum_eq_zero_iff_of_nonneg (a x y)]
  simp only [m,mem_univ,forall_const,ite_eq_right_iff,trivial_iff,sub_eq_zero]

end ClockNetwork.Hands
