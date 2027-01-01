import SplitThreeTest
import SplitRepeat

/-! # A cutoff-independent pair of polynomial states detects the three-normal divergence -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}

open SplitWick.Wave.Cube (Frequency)

/-- A rate at each cutoff, with no choice of subsequence made here. -/
def Amplified (X : ℕ → End) : Prop :=
  ∃ r s : ℕ, r+s=22 ∧ ∃ᶠ j in atTop,
    ((22).factorial:ℝ) * scale j / 2^22 ≤
      ‖Grid.gram (excitation r) (X j (excitation s))‖

theorem amplified {X : ℕ → End}
    (h : ∀ j, vacuum ((Repeat.act shiftTrace)^[22] (X j)) =
      ((22).factorial:ℂ) * -((scale j:ℝ):ℂ)) : Amplified X := by
  refine Repeat.witness X (fun j => ((22).factorial:ℝ) * scale j / 2^22)
    22 1 1 (Eventually.frequently (Eventually.of_forall fun j => ?_))
  rw [←vact,h,←Complex.ofReal_natCast,←Complex.ofReal_neg,←Complex.ofReal_mul,
    mul_neg,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  exact (show _ = ((22).factorial:ℝ) * scale j by ring).trans_le (le_abs_self _)

theorem Amplified.transfer {X Y : ℕ → End} (h : Amplified X)
    (e : ∀ v : Repeat.State, ∀ᶠ j in atTop, Y j v = X j v) : Amplified Y := by
  obtain ⟨r,s,hrs,k⟩ := h
  exact ⟨r,s,hrs,(k.and_eventually (e (excitation s))).mono
    fun _ u => by rw [u.2]; exact u.1⟩

theorem Amplified.unbounded {X : ℕ → End} (h : Amplified X) :
    ∃ r s : ℕ, r+s=22 ∧ ∀ b : ℝ, ∃ᶠ j in atTop,
      b < ‖Grid.gram (excitation r) (X j (excitation s))‖ := by
  obtain ⟨r,s,hrs,k⟩ := h
  have t : Tendsto (fun j => ((22).factorial:ℝ) * scale j / 2^22) atTop atTop :=
    (scale_top.const_mul_atTop (by exact_mod_cast Nat.factorial_pos 22)).atTop_div_const
      (by norm_num)
  exact ⟨r,s,hrs,fun b => (k.and_eventually (t.eventually (eventually_gt_atTop b))).mono
    fun _ u => lt_of_lt_of_le u.2 u.1⟩

theorem Amplified.no_limit {X : ℕ → End} (h : Amplified X) (B : Wave.Form Frequency Slot) :
    ¬ Wave.Converges X B := by
  intro hv
  obtain ⟨r,s,_,hu⟩ := h.unbounded
  let b := ‖B (excitation r) (excitation s)‖ + 1
  have he := (hv (excitation r) (excitation s)).norm.eventually
    (gt_mem_nhds (show ‖B (excitation r) (excitation s)‖ < b by dsimp [b]; linarith))
  obtain ⟨j,h₁,h₂⟩ := ((hu b).and_eventually he).exists
  exact lt_asymm h₁ h₂

theorem normal_amplified : Amplified threeNormal := amplified normal_value

theorem normal_no_limit (B : Wave.Form Frequency Slot) :
    ¬ Wave.Converges (fun j => W.quantum j (.fork (C c) (.fork (C 1) (C c)))) B :=
  normal_amplified.no_limit B

theorem normal_not_safe : ¬ W.Safe (.fork (C c) (.fork (C 1) (C c))) :=
  fun h => normal_no_limit _ h.inside

#print axioms amplified
#print axioms Amplified.transfer
#print axioms Amplified.unbounded
#print axioms Amplified.no_limit
#print axioms normal_amplified
#print axioms normal_no_limit
#print axioms normal_not_safe

end ADM.Split.Three
