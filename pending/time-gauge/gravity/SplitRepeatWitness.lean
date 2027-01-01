import SplitRepeatDefect

/-! # Reducing an iterated adjoint test to fixed pairs of polynomial states -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

theorem entry_act (u v : State) (X : End) :
    Grid.gram u (act shiftTrace X v) = -Complex.I *
      (Grid.gram (shiftTrace u) (X v) - Grid.gram u (X (shiftTrace v))) := by
  have h (b c : State) : Grid.gram u (b-c) = Grid.gram u b - Grid.gram u c := by
    rw [eq_sub_iff_add_eq, ←Grid.gram_add_right, sub_add_cancel]
  rw [act_def,LinearMap.smul_apply,Grid.gram_smul_right,LinearMap.sub_apply,h,trace_symmetric]
  rfl

theorem witness (X : ℕ → End) (b : ℕ → ℝ) (m : ℕ) (u v : State)
    (h : ∃ᶠ j in atTop, 2^m * b j ≤ ‖Grid.gram u (((act shiftTrace)^[m] (X j)) v)‖) :
    ∃ r s : ℕ, r+s=m ∧ ∃ᶠ j in atTop,
      b j ≤ ‖Grid.gram (shiftTrace^[r] u) (X j (shiftTrace^[s] v))‖ := by
  induction m generalizing u v with
  | zero =>
    exact ⟨0,0,rfl,by simpa using h⟩
  | succ m ih =>
    have step : ∃ᶠ j in atTop,
        2^m * b j ≤ ‖Grid.gram (shiftTrace u) (((act shiftTrace)^[m] (X j)) v)‖ ∨
        2^m * b j ≤ ‖Grid.gram u (((act shiftTrace)^[m] (X j)) (shiftTrace v))‖ := by
      refine h.mono fun j hj => ?_
      rw [Function.iterate_succ_apply',entry_act,norm_mul,norm_neg,Complex.norm_I,one_mul,
        pow_succ] at hj
      have hh := hj.trans (norm_sub_le _ _)
      by_contra! a
      linarith
    rcases frequently_or_distrib.mp step with h' | h'
    · obtain ⟨r,s,e,w⟩ := ih _ _ h'
      exact ⟨r+1,s,by omega,by simpa only [Function.iterate_succ_apply] using w⟩
    · obtain ⟨r,s,e,w⟩ := ih _ _ h'
      exact ⟨r,s+1,by omega,by simpa only [Function.iterate_succ_apply] using w⟩

#print axioms entry_act
#print axioms witness

end ADM.Split.Repeat
