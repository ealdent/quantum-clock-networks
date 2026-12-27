import ClockFlow.PatternRule

/-! Binary contrasts. A product over positions sums to zero as soon
as at least one of these positions is unobserved. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}

def value (b : Bool) : ℝ := if b then -1 else 1

def character (T : Finset J) (y : Bits J) := ∏ i ∈ T, value (y i)

def blank (J : Type*) : Bits J := fun _ => false

theorem value_blank : value false=1 := rfl
theorem value_mark : value true= -1 := rfl
theorem value_not (b : Bool) : value (!b)= -value b := by cases b <;> simp [value]

theorem value_norm (b : Bool) : |value b|=1 := by cases b <;> simp [value]

omit [Fintype J] [DecidableEq J] in
theorem char_norm (T : Finset J) (y : Bits J) : |character T y|=1 := by
  simp only [character,Finset.abs_prod,value_norm,prod_const_one]

omit [Fintype J] [DecidableEq J] in
theorem char_blank (T : Finset J) : character T (blank J)=1 := by
  simp only [character,blank,value_blank,prod_const_one]

omit [Fintype J] in
theorem char_flip (h : i ∈ A) (y : Bits J) :
    character A (Cube.flip i y)= -character A y := by
  have m : (∏ j ∈ A.erase i, value (Cube.flip i y j))=∏ j ∈ A.erase i, value (y j) := by
    apply prod_congr rfl
    intro j t
    simp [Cube.flip,Ne.symm (mem_erase.mp t).1]
  rw [character,character,← mul_prod_erase _ _ h,← mul_prod_erase _ (fun j => value (y j)) h,m]
  simp [Cube.flip,value_not]

omit [Fintype J] in
theorem masked_flip (n : i ∉ A) (y : Bits J) :
    hide false A (Cube.flip i y)=hide false A y := by
  funext j
  by_cases e : i=j
  · subst j
    simp [hide,n]
  simp [hide,Cube.flip,e]

theorem cancel_pair (i : J) (f : Bits J → ℝ) (h : ∀ y, f (Cube.flip i y)= -f y) :
    ∑ y, f y=0 := by
  let e : Equiv.Perm (Bits J) := ⟨Cube.flip i,Cube.flip i,flip_flip i,flip_flip i⟩
  have g : ∑ y, f (Cube.flip i y)=∑ y, f y := Equiv.sum_comp e f
  simp_rw [h,sum_neg_distrib] at g
  linarith

theorem char_sum (h : A.Nonempty) : ∑ y, character A y=0 := by
  obtain ⟨i,m⟩ := h
  exact cancel_pair i _ (char_flip m)

theorem char_hidden (h : ¬A ⊆ B) (z : Bits J) :
    group (hide false B) (character A) z=0 := by
  obtain ⟨i,m,n⟩ := not_subset.mp h
  apply cancel_pair i
  intro y
  rw [masked_flip n,char_flip m]
  split <;> simp

end ClockFlow.Schedule
