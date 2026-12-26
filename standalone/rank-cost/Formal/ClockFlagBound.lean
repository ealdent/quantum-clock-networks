import Formal.ClockFlagModes

/-!
Apply the weighted measurement bound to all d-outcome
observers. The correct-packet overlap is the mean of the d
Fourier mode lengths, including the enhanced constant mode.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

def length0 (d : ℕ) (η : ℝ) := Real.sqrt (1+d*η^2)
def meanLength (d : ℕ) (η : ℝ) := ((d:ℝ)-1+length0 d η)/d
def scale (η : ℝ) (q : ZMod d) := if q=0 then (length0 d η)⁻¹ else 1
def ceiling (d : ℕ) (η : ℝ) := ((4-η^2)/d + meanLength d η ^ 2)/5

variable (d : ℕ) (η : ℝ)

theorem length_pos : 0 < length0 d η := by unfold length0; positivity

theorem length_sq : length0 d η ^ 2 = 1+d*η^2 :=
  Real.sq_sqrt (by positivity)

theorem scaling (q : ZMod d) : 0 < scale η q := by
  rw [scale]
  split
  · exact inv_pos.mpr (length_pos d η)
  exact one_pos

variable [NeZero d]
theorem sum_reciprocal :
    (∑ q : ZMod d, (scale η q)⁻¹) = (d:ℝ)-1+length0 d η := by
  have h (q : ZMod d) : (scale η q)⁻¹ = 1 + if q=0 then length0 d η - 1 else 0 := by
    by_cases u : q = 0 <;> simp [scale,u]
  simp only [h,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',
    mem_univ,if_true]
  ring

theorem weighted_total :
    Witness.weightedMass (scale η) (Witness.change (tag (d:=d) η)) =
      (d:ℝ)-1+length0 d η := by
  rw [← sum_reciprocal,Witness.weightedMass]
  refine sum_congr rfl fun q _ => ?_
  rw [mode_weight,scale]
  split
  · rw [← length_sq]
    have g := (length_pos d η).ne'
    field_simp
  norm_num

theorem bound (Q : Meter d (Window d)) : chance Q η ≤ ceiling d η := by
  have e := Witness.score_bound Q (tag η) (scale η) (scaling d η)
  rw [weighted_total,Witness.inverseMean,sum_reciprocal] at e
  rw [chance_eq,ceiling,meanLength]
  have h : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl e) (by positivity : (0:ℝ) ≤ 5*d)).trans_eq ?_
  field_simp

end ClockNetwork.Flag
