import ClockFlow.PhaseCharacter

/-! Squared entries of a Hilbert-Schmidt projector normalized to
unit Frobenius length. The four budget tests are expressed on the
entries of the matrix and can be checked without factoring the space. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open Finset Static
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Panel (I : Type*) := Cell I → Cell I → ℂ

def row (P : Panel I) (u : Cell I) := ∑ v, ‖P u v‖^2

def tag (i : I) (u : Cell I) : ℝ :=
  (if i = u.1 then 1 else 0) + (if i = u.2 then 1 else 0)

structure Spread (P : Panel I) : Prop where
  symm : ∀ u v, ‖P u v‖ = ‖P v u‖
  normalized : ∑ u, row P u = 1
  trace : ∑ u, (if u.1 = u.2 then row P u else 0) ≤ 1/2
  slot : ∀ u, ‖P u u‖^2 ≤ row P u / 2
  load : ∀ i, ∑ u, tag i u * row P u ≤ 2 / Fintype.card I

variable {P : Panel I}

def saved (P : Panel I) (u v : Cell I) : ℝ :=
  if (u.1 = u.2 ∧ v.1 = v.2) ∨ (u.1 = v.1 ∧ u.2 = v.2) then ‖P u v‖^2 else 0

theorem one_row (h : Spread P) (u : Cell I) :
    ∑ v, saved P u v ≤ row P u / 2 + (if u.1=u.2 then row P u else 0)/2 := by
  by_cases d : u.1=u.2
  · rw [if_pos d,add_halves]
    refine sum_le_sum fun v _ => ?_
    unfold saved
    split_ifs
    · exact le_rfl
    exact sq_nonneg _
  rw [if_neg d,zero_div,add_zero,sum_eq_single u]
  · simpa [saved] using h.slot u
  · intro v _ ne
    have e : ¬(u.1=v.1 ∧ u.2=v.2) := fun eq => ne (Prod.ext eq.1 eq.2).symm
    simp [saved,d,e]
  · simp

theorem fixed_mass (h : Spread P) : ∑ u, ∑ v, saved P u v ≤ 3/4 := by
  apply (sum_le_sum fun u _ => one_row h u).trans
  rw [sum_add_distrib,← sum_div,← sum_div,h.normalized]
  linarith only [h.trace]

def incident (P : Panel I) (i : I) (u v : Cell I) :=
  (tag i u + tag i v) * ‖P u v‖^2

theorem site_mass (h : Spread P) (i : I) :
    ∑ u, ∑ v, incident P i u v ≤ 4/Fintype.card I := by
  have a : ∑ u, ∑ v, tag i u * ‖P u v‖^2 ≤ 2 / Fintype.card I := by
    simpa only [← mul_sum,row] using h.load i
  have b : ∑ u, ∑ v, tag i v * ‖P u v‖^2 ≤ 2 / Fintype.card I := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) a
    refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
    rw [h.symm u v]
  simp only [incident,add_mul,sum_add_distrib]
  exact (add_le_add a b).trans_eq (by rw [← add_div]; norm_num)

omit [Fintype I] in
theorem tag_pos (i : I) (u v : Cell I) :
    0 ≤ tag i u + tag i v := by unfold tag; split_ifs <;> norm_num

omit [Fintype I] in
theorem tag_cover (i : I) (u v : Cell I)
    (h : ¬(i ≠ u.1 ∧ i ≠ u.2 ∧ i ≠ v.1 ∧ i ≠ v.2)) : 1 ≤ tag i u + tag i v := by
  unfold tag
  split_ifs <;> first | norm_num1; done | tauto

end ClockFlow.PhaseOrbit
