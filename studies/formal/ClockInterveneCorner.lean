import Formal.ClockInterveneCorrelation

/-! A complementary transition is the only correlation left by
pinching the target. Every proper subsystem misses it. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def ends (x y : Pair) := x = y ∨ (x = low ∧ y = high) ∨ (x = high ∧ y = low)
def Sparse (a : Table Pair) := ∀ x y, a x y ≠ 0 → ends x y

theorem only_ends (x y : Pair) (h : ends x y) :
    energy x ≠ energy y → (x = low ∧ y = high) ∨ (x = high ∧ y = low) := by
  intro k
  exact h.resolve_left (fun e => k (congrArg energy e))

theorem opposite {i j : Box} (a : ends i.1 j.1) (b : ends i.2 j.2)
    (no : energy i.1 ≠ energy j.1) (h : whole i = whole j) :
    (i = slot low ∧ j = slot high) ∨ (i = slot high ∧ j = slot low) := by
  have ne : energy i.2 ≠ energy j.2 := by
    simp only [whole,sumLaw] at h
    intro k
    exact no (add_right_cancel (h.trans (by rw [k])))
  rcases i with ⟨p,q⟩
  rcases j with ⟨r,s⟩
  rcases only_ends p r a no with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases only_ends q s b ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [energy,whole,sumLaw,charge,low,high,slot,flip] at *

theorem cut_difference {a b : Table Pair} (p : Sparse a) (q : Sparse b)
    (s : State a) (r : State b) (d : ℝ) (z : a low high * b high low = (d:ℂ))
    (i j : Box) :
    cut whole (tensor a b) i j - separate (cut whole (tensor a b)) i j =
      (d:ℂ) * corner i j := by
  have z' : a high low * b low high = (d:ℂ) := by
    rw [entry_symm s.gram high low,entry_symm r.gram low high,← map_mul,z,conj_ofReal]
  rw [show separate (cut whole (tensor a b)) = _ from separate_cut energy energy s r]
  by_cases x : i = slot low ∧ j = slot high
  · obtain ⟨rfl,rfl⟩ := x
    rw [show corner (slot low) (slot high) = 1 by
      simp [corner,slot,low,high]]
    change (if whole (slot low) = whole (slot high) then a low high * b high low else 0) -
      cut energy a low high * cut energy b high low = _
    rw [z]
    norm_num [whole,sumLaw,charge,energy,slot,low,high,cut,flip]
  by_cases y : i = slot high ∧ j = slot low
  · obtain ⟨rfl,rfl⟩ := y
    rw [show corner (slot high) (slot low) = 1 by simp [corner,slot,low,high]]
    change (if whole (slot high) = whole (slot low) then a high low * b low high else 0) -
      cut energy a high low * cut energy b low high = _
    rw [z']
    norm_num [whole,sumLaw,charge,energy,slot,low,high,cut,flip]
  have c : corner i j = 0 := by simp [corner,x,y]
  rw [c,mul_zero,sub_eq_zero]
  simp only [cut,tensor,withProgram]
  by_cases e : energy i.1 = energy j.1
  · have h : whole i = whole j ↔ energy i.2 = energy j.2 :=
      by simp [whole,sumLaw,e]
    simp [h,e,mul_ite]
  rw [if_neg e,zero_mul]
  split
  · next g =>
    by_contra m
    exact (not_or.mpr ⟨x,y⟩) (opposite (p _ _ (left_ne_zero_of_mul m))
      (q _ _ (right_ne_zero_of_mul m)) e g)
  · rfl

theorem bell_sparse : Sparse (pairDM false false) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [ends,low,high,pairDM,outer,bell]

theorem shadow_difference (i j : Box) :
    shadow i j - separate shadow i j = (↑(1/4 : ℝ) : ℂ) * corner i j := by
  refine cut_difference bell_sparse bell_sparse (pair_state _ _) (pair_state _ _) _ ?_ _ _
  norm_num [pairDM,outer,bell,low,high,sgn,scale_real,scale_sq]

theorem shadow_exact (ε : ℝ) : Link shadow ε ↔ 1/4 ≤ ε := by
  constructor
  · intro h
    have a := correlation_floor shadow_model.2.1 h
    rw [shadow_model.2.2.2.1,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at a
    linarith
  intro h F b
  exact (link_from_corner (by norm_num) shadow_difference F b).trans h

end ClockNetwork.Intervene.PairTest
