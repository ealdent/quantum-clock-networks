import SplitThreeInner
import SplitThreeSupport
import SplitMomentScale

/-! # Exact extensive divergence of the three-normal commutator -/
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

def scale (j : ℕ) : ℝ := 3 * count (W.index j) * lambda (W.index j)

/-- This is the divided coefficient. The derivative itself has a factor of 22!. -/
theorem normal_coefficient (j : ℕ) :
    vacuum (part 22 (threeNormal j)) = -((scale j:ℝ):ℂ) := by
  have e := congrArg Complex.ofReal (cosine_sq (W.index j) (W.index_ge j))
  push_cast at e
  rw [jet_twenty_two,lower,six_cancel (W.index_ge j),e]
  unfold scale
  push_cast
  ring

theorem scale_ratio :
    Tendsto (fun j => scale j / count (W.index j)) atTop (𝓝 3) := by
  have h := (lambda_tendsto.comp W.index_top).const_mul 3
  rw [mul_one] at h
  refine h.congr fun j => ?_
  dsimp [scale]
  field_simp [(count_pos (W.index j)).ne']

theorem scale_top : Tendsto scale atTop atTop := by
  have h := scale_ratio.pos_mul_atTop (by norm_num) Moment.count_top
  apply h.congr
  exact fun j => div_mul_cancel₀ _ (count_pos _).ne'

theorem undivided {X : End} {b : ℂ} (hb : vacuum (part 22 X) = b) :
    vacuum ((Repeat.act shiftTrace)^[22] X) = ((22).factorial:ℂ) * b := by
  rw [part,map_smul,smul_eq_mul] at hb
  rw [←hb,mul_inv_cancel_left₀]
  exact_mod_cast Nat.factorial_ne_zero 22

theorem normal_value (j : ℕ) :
    vacuum ((Repeat.act shiftTrace)^[22] (threeNormal j)) =
      ((22).factorial:ℂ) * -((scale j:ℝ):ℂ) :=
  undivided (normal_coefficient j)

theorem normal_bottom :
    Tendsto (fun j => (vacuum ((Repeat.act shiftTrace)^[22] (threeNormal j))).re)
      atTop atBot := by
  simp only [normal_value, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_re,mul_neg]
  exact tendsto_neg_atTop_atBot.comp
    (scale_top.const_mul_atTop (by exact_mod_cast Nat.factorial_pos 22))

#print axioms normal_coefficient
#print axioms scale_ratio
#print axioms scale_top
#print axioms undivided
#print axioms normal_value
#print axioms normal_bottom

end ADM.Split.Three
