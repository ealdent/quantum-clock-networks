import Formal.ClockInterveneFrontierAdaptive

/-! The converse still holds with arbitrary fixed independent stationary apparatus, including internal memories, settings and a source of shared randomness. No bound on the finite apparatus dimension is used. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype I]
def expect (T : Table I) (F : Table (X × I)) : Table X :=
  fun x y => ∑ i, ∑ j, T j i * F (x,i) (y,j)

theorem expect_pos {T : Table I} {F : Table (X × I)}
    (p : Positive T) (q : Positive F) : Positive (expect T F) := by
  obtain ⟨D,d,v,w⟩ := times_pos (lift_pos (transpose p) Prod.snd) q
  refine ⟨D,d,fun x k => ∑ i, v (x,i) k,?_⟩
  intro x y
  have a (i j : I) : T j i * F (x,i) (y,j) =
      ∑ k, v (x,i) k * conj (v (y,j) k) := w (x,i) (y,j)
  simp only [expect,a,map_sum,sum_mul,mul_sum]
  conv_rhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]

theorem expect_binary {T : Table I} {F : Table (X × I)}
    (p : State T) (q : Binary F) : Binary (expect T F) := by
  refine ⟨expect_pos p.gram q.yes,?_⟩
  have a : diagOne - expect T F = expect T (diagOne - F) := by
    funext x y
    have w : (∑ i, ∑ j, T j i * diagOne (x,i) (y,j)) = diagOne x y := by
      by_cases h : x = y
      · simpa [diagOne,h,total] using p.one
      simp [diagOne,h]
    simp only [expect,Pi.sub_apply,mul_sub,sum_sub_distrib,w]
  rw [a]
  exact expect_pos p.gram q.no

variable [Fintype X]
theorem expect_rule (R : Table X) (T : Table I) (F : Table (X × I)) :
    weight (tensor R T) F = weight R (expect T F) := by
  simp only [weight,tensor,withProgram,Fintype.sum_prod_type,expect,mul_sum,mul_assoc]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

omit [Fintype X] [Fintype I] in
theorem split {J : I → ℝ} {T : Table I} (t : Invariant J T) (G : X → ℝ) (R : Table X) :
    tensor (cut G R) T = cut (sumLaw G J) (tensor R T) := by
  funext x y
  by_cases a : J x.2 = J y.2
  · simp [tensor,withProgram,cut,sumLaw,a,ite_mul]
  simp [tensor,withProgram,cut,t x.2 y.2 a]

theorem auxiliary {G : X → ℝ} {J : I → ℝ} {T : Table I} (s : State T) (t : Invariant J T)
    {f : Table (X × I) → ℝ} (z : process (sumLaw G J) f) :
    process G (fun R => f (tensor R T)) := by
  obtain ⟨F,e,a,b⟩ := z
  refine ⟨expect T F,expect_binary s e,fun R => ?_,fun R => ?_⟩
  · simp only [a,expect_rule]
  simp only [split t,b]

theorem with_apparatus [Fintype A] [Fintype B] {h : A → ℝ} {k : B → ℝ} {α : ℝ}
    {J : I → ℝ} {T : Table I} (s : State T) (t : Invariant J T)
    {f : Table (Joint A B × I) → ℝ} (z : process (sumLaw (first (sumLaw h k)) J) f)
    (c : ∀ R, allowed h k R → f (tensor R T) ≤ α) :
    f (tensor (signal (A × B)) T) ≤ curve (sumLaw h k) α :=
  process_bound (auxiliary s t z) c

end Frontier

end ClockNetwork.Intervene.Visibility
