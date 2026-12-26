import Formal.ClockInterveneSeparable

/-! A sharp example in which no entanglement, no measured marginal
and no knowledge of a private command is needed for the imitation. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

theorem mild_balanced : Balanced mild := by
  intro i j h
  have x := soft_sparse i.1 j.1 (left_ne_zero_of_mul h)
  rcases x with e | ⟨e,k⟩ | ⟨e,k⟩
  · simp [e]
  · simp [e,k,low,high]
  · simp [e,k,low,high]

theorem mild_signal (a b : Bool) :
    fringe (set a b mild) = wave false false a b / 4 := by
  rw [four_terms]
  cases a <;> cases b <;>
    norm_num [signal,slot,mild,tensor,withProgram,soft,ends,low,high,up,down,flip,
      wave,turn,sgn]

theorem mild_rate (a b : Bool) :
    rate (set a b mild) = if a = b then (if a then 7/16 else 9/16) else 1/2 := by
  rw [rate_formula (set_state (ρ := mild) (tensor_state soft_ok soft_ok) a b),mild_signal]
  cases a <;> cases b <;> norm_num [wave,sgn,div_ofNat_re]

theorem mild_best : State mild ∧ Independent mild ∧ Separable mild ∧
    gap mild rate = 1/8 ∧ ¬ Invariant whole mild := by
  have k : gap mild rate = 1/8 := by rw [gap,mild_rate,mild_rate]; norm_num
  refine ⟨tensor_state soft_ok soft_ok,prepared soft_ok soft_ok,mild_separable,k,?_⟩
  intro h
  rw [gap,same_input h (show Independent mild from prepared soft_ok soft_ok)] at k
  norm_num at k

theorem fake_difference (i j : Box) :
    fake i j - separate fake i j = (↑(1/16:ℝ) : ℂ) * corner i j := by
  refine cut_difference soft_sparse soft_sparse soft_ok soft_ok _ ?_ i j
  norm_num [soft,ends,low,high]

theorem fake_best : State fake ∧ Invariant whole fake ∧ Separable fake ∧
    (∀ a b r s, count fake a b r s = count mild a b r s) ∧
    gap fake rate = 1/8 ∧ ¬ Independent fake := by
  have k : gap fake rate = 1/8 := by
    rw [fake,gap,same_rate,same_rate]
    exact mild_best.2.2.2.1
  refine ⟨cut_state _ mild_best.1,fixed _ _,fake_separable,same_counts _,k,?_⟩
  intro h
  rw [gap,same_input (ρ := fake) (E := energy) (fixed whole mild) h] at k
  norm_num at k

theorem fake_product : separate fake = blank := by
  rw [show separate fake = _ from separate_cut energy energy soft_ok soft_ok,soft_diagonal]
  rfl

theorem all_proper {F : Table Box} (h : ∀ i j, F i j ≠ 0 → unchangedBit i j) :
    weight fake F = weight blank F := by
  rw [forget_one fake_difference h,fake_product]

theorem fake_correlation (ε : ℝ) : Link fake ε ↔ 1/16 ≤ ε := by
  constructor
  · intro h
    have a := correlation_floor fake_best.2.1 h
    rw [fake_best.2.2.2.2.1,abs_of_pos (by norm_num : (0:ℝ)<1/8)] at a
    linarith
  intro h F b
  exact (link_from_corner (by norm_num) fake_difference F b).trans h

end ClockNetwork.Intervene.PairTest
