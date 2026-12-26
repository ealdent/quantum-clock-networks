import Formal.ClockOverlapTomography

/-! A second two-copy test, now sensitive to the *phase* of the
pair. Its two factors separately reverse sign under a register swap.
Their product does not. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open MatrixTest Wire Resident ComplexConjugate Classical
variable {V : Type}

def Odd (D : V × V → ℝ) := ∀ z, D z.swap = -D z
def Z (D : V × V → ℝ) : Op (V × V) := diag (fun z => D z)
def Y (D : V × V → ℝ) : Op (V × V) :=
  fun z t => if z.swap = t then -Complex.I * D z else 0
def tensor (A B : Op (V × V)) : Op ((V × V) × (V × V)) := fun u v =>
  A u.1 v.1 * B u.2 v.2
def reverse (w : (V × V) × (V × V)) := (w.1.swap,w.2.swap)

theorem real_test {D : V × V → ℝ} (k : Odd D) :
    Hermitian (Z D) ∧ Hermitian (Y D) ∧ Hermitian (tensor (Z D) (Y D)) := by
  have a : Hermitian (Z D) := by
    intro z t
    by_cases e : z = t
    · subst t; simp [Z,diag]
    · simp [Z,diag,e,Ne.symm e]
  have b : Hermitian (Y D) := by
    intro z t
    by_cases e : z.swap = t
    · subst t; simp [Y,k z]
    · have v : t.swap ≠ z := fun h => e (by rw [← h,Prod.swap_swap])
      simp [Y,e,v]
  exact ⟨a,b,fun z t => by simp only [tensor,map_mul,← a _ _,← b _ _]⟩

theorem unbiased {D : V × V → ℝ} (k : Odd D) (u v : (V × V) × (V × V)) :
    tensor (Z D) (Y D) (reverse u) (reverse v) = tensor (Z D) (Y D) u v := by
  have eq (z t : V × V) : z.swap = t.swap ↔ z = t := (Equiv.prodComm V V).injective.eq_iff
  have e (z t : V × V) : z = t.swap ↔ z.swap = t := by
    simpa only [Prod.swap_swap] using eq z.swap t
  simp only [tensor,Z,Y,diag,reverse,Prod.swap_swap,eq,e _ _,k _,Complex.ofReal_neg]
  split_ifs <;> ring

open Finset
variable [Fintype V]

theorem diagonal_mean (D : V × V → ℝ) (u : Double V) :
    mean (Z D) u = ∑ z, (D z : ℂ) * entry u z z := by
  simp [mean,Z,MatrixTest.diag,ite_mul]

theorem exchange_mean (D : V × V → ℝ) (u : Double V) :
    mean (Y D) u = ∑ z, -Complex.I * D z * entry u z z.swap := by
  simp [mean,Y,ite_mul]

def two_mean (C : Op ((V × V) × (V × V))) (u : Double V) :=
  ∑ x, ∑ y, C x y * (entry u x.1 y.1 * entry u x.2 y.2)

theorem independent_mean (A B : Op (V × V)) (u : Double V) :
    two_mean (tensor A B) u = mean A u * mean B u := by
  rw [two_mean,Fintype.sum_prod_type,mean,mean,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [tensor]
  ring

end ClockNetwork.Overlap.Pair
