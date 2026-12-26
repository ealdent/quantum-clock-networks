import Formal.ClockInterveneSector

/-! Two sources, each of which can be shared between two observers.
Product preparation of a clock pair and a meter pair is a different
independence assumption from the freshness of the two commands. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

variable {X Y : Type}

abbrev tensor (a : Table X) (b : Table Y) := withProgram a b
def sumLaw (H : X → ℝ) (E : Y → ℝ) (k : X × Y) := H k.1 + E k.2

def left [Fintype Y] (ρ : Table (X × Y)) : Table X :=
  fun i j => ∑ k, ρ (i,k) (j,k)
def right [Fintype X] (ρ : Table (X × Y)) : Table Y :=
  fun i j => ∑ k, ρ (k,i) (k,j)

theorem left_fixed [Fintype Y] {H : X → ℝ} {E : Y → ℝ} {ρ : Table (X × Y)}
    (h : Invariant (sumLaw H E) ρ) : Invariant H (left ρ) := by
  intro i j ne
  exact sum_eq_zero fun k _ => h (i,k) (j,k) (by simpa [sumLaw] using ne)

theorem right_fixed [Fintype X] {H : X → ℝ} {E : Y → ℝ} {ρ : Table (X × Y)}
    (h : Invariant (sumLaw H E) ρ) : Invariant E (right ρ) := by
  intro i j ne
  exact sum_eq_zero fun k _ => h (k,i) (k,j) (by simpa [sumLaw] using ne)

theorem tensor_fixed {H : X → ℝ} {E : Y → ℝ} {a : Table X} {b : Table Y}
    (s : Invariant H a) (r : Invariant E b) : Invariant (sumLaw H E) (tensor a b) := by
  intro i j ne
  simp only [sumLaw] at ne
  by_cases h : H i.1 = H j.1
  · have e : E i.2 ≠ E j.2 := by simpa [h] using ne
    simp [tensor,withProgram,r _ _ e]
  simp [tensor,withProgram,s _ _ h]

variable [Fintype X] [Fintype Y]

theorem tensor_state {a : Table X} {b : Table Y} (s : State a) (r : State b) :
    State (tensor a b) := by
  obtain ⟨D,inst,v,h⟩ := s.gram
  obtain ⟨F,inst',u,g⟩ := r.gram
  constructor
  · rw [total,Fintype.sum_prod_type]
    have k := r.one
    unfold total at k
    simpa only [tensor,withProgram,← mul_sum,k,mul_one] using s.one
  refine ⟨D × F,inferInstance,fun x y => v x.1 y.1 * u x.2 y.2,?_⟩
  intro i j
  simp only [tensor,withProgram,h i.1 j.1,g i.2 j.2,Fintype.sum_prod_type,
    sum_mul,mul_sum,map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem left_state {ρ : Table (X × Y)} (s : State ρ) : State (left ρ) := by
  obtain ⟨D,inst,v,h⟩ := s.gram
  constructor
  · simpa only [total,Fintype.sum_prod_type,left] using s.one
  refine ⟨Y × D,inferInstance,fun i y => v (i,y.1) y.2,?_⟩
  intro i j
  simp only [left,h,Fintype.sum_prod_type]

theorem right_state {ρ : Table (X × Y)} (s : State ρ) : State (right ρ) := by
  obtain ⟨D,inst,v,h⟩ := s.gram
  constructor
  · rw [total]
    unfold right
    rw [sum_comm]
    simpa only [total,Fintype.sum_prod_type] using s.one
  refine ⟨X × D,inferInstance,fun i y => v (y.1,i) y.2,?_⟩
  intro i j
  simp only [right,h,Fintype.sum_prod_type]

theorem marginals {a : Table X} {b : Table Y} (s : State a) (r : State b) :
    left (tensor a b) = a ∧ right (tensor a b) = b := by
  have h := s.one
  have g := r.one
  unfold total at *
  constructor <;> funext i j <;> simp [left,right,tensor,withProgram,← mul_sum,← sum_mul,h,g]

def separate (ρ : Table (X × Y)) := tensor (left ρ) (right ρ)
def Independent (ρ : Table (X × Y)) := separate ρ = ρ

theorem prepared {a : Table X} {b : Table Y} (s : State a) (r : State b) :
    Independent (tensor a b) := by
  obtain ⟨l,k⟩ := marginals s r
  rw [Independent,separate,l,k]

theorem separate_state {ρ : Table (X × Y)} (h : State ρ) : State (separate ρ) :=
  tensor_state (left_state h) (right_state h)

theorem restored {ρ : Table (X × Y)} (h : State ρ) : Independent (separate ρ) :=
  prepared (left_state h) (right_state h)

/-- Re-pair the clock from the first preparation with the meter
from the second. Sum every outcome on the two unused systems. -/
def cross (ρ : Table ((X × Y) × (X × Y))) : Table (X × Y) :=
  fun u v => ∑ a, ∑ b, ρ ((u.1,a),(b,u.2)) ((v.1,a),(b,v.2))

theorem cross_product (ρ σ : Table (X × Y)) :
    cross (tensor ρ σ) = tensor (left ρ) (right σ) := by
  funext i j
  simp only [cross,tensor,withProgram,left,right,← mul_sum,← sum_mul]

theorem cross_same (ρ : Table (X × Y)) : cross (tensor ρ ρ) = separate ρ :=
  cross_product ρ ρ

omit [Fintype X] [Fintype Y] in
theorem cross_free (H : X → ℝ) (E : Y → ℝ) (x x' : X) (y y' : Y) :
    sumLaw (sumLaw H E) (sumLaw H E) ((x,y),(x',y')) =
      sumLaw (sumLaw H E) (sumLaw H E) ((x,y'),(x',y)) := by simp [sumLaw]; ring

/-- Re-pairing the same two laws preserves the energy of every
configuration in this additive model. The map is a self-inverse permutation. -/
def exchange : ((X × Y) × (X × Y)) ≃ ((X × Y) × (X × Y)) where
  toFun u := ((u.1.1,u.2.2),(u.2.1,u.1.2))
  invFun u := ((u.1.1,u.2.2),(u.2.1,u.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

end ClockNetwork.Intervene.PairTest
