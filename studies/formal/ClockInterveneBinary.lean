import Formal.ClockInterveneTurns

/-! Positive operators specified by Gram factors. Bounds on coherences
of arbitrary normalized states and binary measurement effects. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate
variable {X : Type}

def diagOne (i j : X) : ℂ := by
  classical
  exact if i = j then 1 else 0

def Positive (F : Table X) := ∃ (D : Type) (_ : Fintype D) (v : X → D → ℂ),
  ∀ i j, F i j = ∑ k, v i k * conj (v j k)

structure Binary (F : Table X) : Prop where
  yes : Positive F
  no : Positive (diagOne - F)

theorem diagonal (F : Table X) (h : Positive F) (i : X) : 0 ≤ (F i i).re := by
  obtain ⟨D,inst,v,r⟩ := h
  rw [r,re_sum]
  simp only [mul_conj,ofReal_re]
  exact sum_nonneg fun _ _ => normSq_nonneg _

theorem entry_symm {F : Table X} (h : Positive F) (i j : X) : F i j = conj (F j i) := by
  obtain ⟨D,inst,v,r⟩ := h
  simp only [r,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem entry_bound {F : Table X} (h : Positive F) (i j : X) :
    2 * ‖F i j‖ ≤ (F i i).re + (F j j).re := by
  obtain ⟨D,inst,v,r⟩ := h
  simp only [r,re_sum,← sum_add_distrib,mul_conj,ofReal_re,normSq_eq_norm_sq]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul,norm_conj]
  nlinarith [sq_nonneg (‖v i k‖ - ‖v j k‖)]

theorem half_effect {F : Table X} (h : Binary F) {i j : X} (ne : i ≠ j) :
    ‖F i j‖ ≤ 1/2 := by
  have a := entry_bound h.yes i j
  have b := entry_bound h.no i j
  simp [diagOne,ne] at b
  linarith

theorem half_state [Fintype X] {ρ : Table X} (h : State ρ) {i j : X} (ne : i ≠ j) :
    ‖ρ i j‖ ≤ 1/2 := by
  classical
  have t := congrArg Complex.re h.one
  rw [total,re_sum,one_re] at t
  have m : (∑ k ∈ ({i,j} : Finset X), (ρ k k).re) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun k _ _ => diagonal _ h.gram k).trans_eq t
  rw [sum_pair ne] at m
  linarith [entry_bound h.gram i j]

theorem plus_pos {F G : Table X} (a : Positive F) (b : Positive G) : Positive (F+G) := by
  obtain ⟨D,inst,v,r⟩ := a
  obtain ⟨T,inst',u,k⟩ := b
  refine ⟨D ⊕ T,inferInstance,fun i => Sum.elim (v i) (u i),?_⟩
  intro i j
  simp only [Pi.add_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,r,k]

theorem lift_pos {Y : Type} {F : Table X} (h : Positive F) (g : Y → X) :
    Positive (fun i j => F (g i) (g j)) := by
  obtain ⟨D,inst,v,r⟩ := h
  exact ⟨D,inst,fun i => v (g i),fun i j => r _ _⟩

theorem times_pos {F G : Table X} (a : Positive F) (b : Positive G) :
    Positive (fun i j => F i j * G i j) := by
  obtain ⟨D,inst,v,r⟩ := a
  obtain ⟨T,inst',u,k⟩ := b
  refine ⟨D × T,inferInstance,fun i p => v i p.1 * u i p.2,?_⟩
  intro i j
  simp only [r,k,Fintype.sum_prod_type,sum_mul,mul_sum,map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end ClockNetwork.Intervene.PairTest
