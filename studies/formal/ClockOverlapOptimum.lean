import Formal.ClockOverlapCut

/-! Existence and a first order test for the best possible answer.
There is no discreteness or rationality assumption about the weights. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

variable {c J : Table V}

theorem origin (a : Nonneg c) : Free c 0 :=
  ⟨by intro i j; simp,by intro i; simp [row],a⟩

omit [Fintype V] in
private theorem closedAll (p : V → Table V → Prop)
    (h : ∀ i, IsClosed {f | p i f}) : IsClosed {f | ∀ i, p i f} := by
  rw [show {f | ∀ i, p i f} = ⋂ i, {f | p i f} by ext; simp]
  exact isClosed_iInter h

theorem compact (c : Table V) : IsCompact {J | Free c J} := by
  let lo : Table V := fun i j => -c j i
  apply (isCompact_Icc (a := lo) (b := c)).of_isClosed_subset
  · have shape : {J | Free c J} = {J | (∀ i j, J i j = -J j i) ∧
        (∀ i, row J i = 0) ∧ (∀ i j, J i j ≤ c i j)} := by
      ext J
      exact ⟨fun t => ⟨t.skew,t.zero,t.le⟩,fun t => ⟨t.1,t.2.1,t.2.2⟩⟩
    rw [shape]
    refine IsClosed.inter (closedAll _ fun i => closedAll _ fun j => ?_)
      (IsClosed.inter (closedAll _ fun i => ?_)
        (closedAll _ fun i => closedAll _ fun j => ?_))
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · unfold row
      exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
  · intro J (f : Free c J)
    refine ⟨fun i j => ?_,f.le⟩
    change -c j i ≤ J i j
    rw [f.skew i j]
    exact neg_le_neg (f.le _ _)

theorem maximum (a : Nonneg c) (o : V) (yes : V → Prop) :
    ∃ J, Free c J ∧ ∀ K, Free c K → score o yes K ≤ score o yes J := by
  have t : Continuous (score o yes) := by
    unfold score
    apply continuous_finset_sum
    intro i _
    by_cases b : yes i <;> simp only [b,if_true,if_false] <;> fun_prop
  obtain ⟨J,f,k⟩ := (compact c).exists_isMaxOn ⟨0,origin a⟩ t.continuousOn
  exact ⟨J,f,fun _ u => k u⟩

/-- A direction that respects all tight one-sided bounds. -/
def Tangent (c J D : Table V) := Skew D ∧ ∀ i j, 0 < D i j → J i j < c i j

omit [Fintype V] in
theorem combine {D E : Table V} (a : Tangent c J D) (b : Tangent c J E) :
    Tangent c J (D + E) := by
  constructor
  · intro i j
    simp only [Pi.add_apply]
    rw [a.1 i j,b.1 i j,neg_add]
  · intro i j p
    by_cases t : 0 < D i j
    · exact a.2 i j t
    exact b.2 i j (by simp only [Pi.add_apply] at p; linarith)

theorem improve {D : Table V} (f : Free c J) (t : Tangent c J D)
    (flat : ∀ i, row D i = 0) (o : V) (yes : V → Prop) (p : 0 < score o yes D) :
    ∃ K, Free c K ∧ score o yes J < score o yes K := by
  let w (ij : V × V) :=
    if 0 < D ij.1 ij.2 then (c ij.1 ij.2 - J ij.1 ij.2) / D ij.1 ij.2 else 1
  obtain ⟨b,_,k⟩ := exists_min_image univ w ⟨(o,o),mem_univ _⟩
  have pos : 0 < w b := by
    unfold w
    split
    · exact div_pos (sub_pos.mpr (t.2 _ _ ‹_›)) ‹_›
    · exact zero_lt_one
  refine ⟨J + w b • D,⟨?_,?_,?_⟩,?_⟩
  · intro i j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [f.skew i j,t.1 i j]
    ring
  · intro i
    simp only [row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
    change row J i + w b * row D i = 0
    rw [flat,f.zero,mul_zero,add_zero]
  · intro i j
    change J i j + w b * D i j ≤ _
    by_cases a : 0 < D i j
    · have m := k (i,j) (mem_univ _)
      change w b ≤ (if 0 < D i j then (c i j-J i j)/D i j else 1) at m
      rw [if_pos a,le_div_iff₀ a] at m
      linarith
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_gt a))).trans
      (f.le _ _)
  · rw [score_add,lt_add_iff_pos_right]
    convert mul_pos pos p using 1
    rw [score,score,mul_sum]
    exact sum_congr rfl fun i _ => by split <;> simp

end ClockNetwork.Overlap.Network
