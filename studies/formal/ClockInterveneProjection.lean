import Formal.ClockInterveneAlmost

/-! Only the matching branch contributes to the coincidence rate. A lowest-level meter is still an output of the experiment and always gives a no here. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Approximation
open scoped Classical
open Bridge Harmonics
variable {d l : ℕ}
def row (i : Fin d) : Clocks d × Store d := (high i,(),i)

theorem align_high (i : Fin d) :
    aligned (d+1) (high i,high i) = amp (Fin (d+1)) * amp (Fin (d+1)) := by
  simp [aligned,high,twin,wavePair,order]

theorem align_low (i : Fin d) : aligned (d+1) (high i,low d) = 0 := by
  simp [aligned,high,twin,low,wavePair,order]

theorem measure (i j : Fin d) :
    adjoint send ((response (d+1)).E (true,true)) (row i) (row j) =
    (keep d:ℂ)*((↑(d+1:ℕ):ℂ)⁻¹)^2 := by
  rw [event,adjoint,Fintype.sum_option]
  have v (a : Fin d) :
      ∑ b, ∑ c, send (row j).2 c (some a) * conj (send (row i).2 b (some a)) *
        outer (aligned (d+1)) ((row i).1,b) ((row j).1,c) = 0 := by
    refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    by_cases h : b = low d
    · simp [row,h,outer,align_low]
    simp [row,send,h]
  rw [sum_eq_zero (fun a _ => v a)]
  rw [add_zero,sum_eq_single (high i)]
  case h₀ =>
    intro b _ g
    simp [row,send,g]
  case h₁ => simp
  rw [sum_eq_single (high j)]
  case h₀ =>
    intro b _ g
    simp [row,send,g]
  case h₁ => simp
  simp only [row,send,if_true,outer,align_high,conj_ofReal,map_mul]
  have e : (Real.sqrt (keep d):ℂ) * ↑(Real.sqrt (keep d)) = keep d := by
    rw [← ofReal_mul,Real.mul_self_sqrt (interval d).1]
  have b : amp (Fin (d+1)) * conj (amp (Fin (d+1))) = ((↑(d+1:ℕ):ℂ)⁻¹) := by
    simp only [norm_amp,Fintype.card_fin]
  rw [← b,← e]
  ring

def phaseRow (i : Fin l) (j : Fin d) := Ladder.mode (d+1) i.val ^ j.succ.val
def stateAt (d : ℕ) (i : Fin l) :=
  Bridge.first P Q 0 0 (tick (d+1)) (outer (start d)) (i,i)

theorem rotates (i : Fin l) (j : Fin d) :
    Pulse.wave (phase (fun x : Clocks d × Store d => P x.1 + (0:Unit → ℝ) x.2.1)
        (fun x => Q x.1 + (0:Unit → ℝ) x.2.1) (tick (d+1)) (i,i) (row j)) =
      phaseRow i j := by
  rw [phaseRow,Ladder.powers,Ladder.mode]
  congr 1
  simp only [phase,row,P,Q,tick,high,twin,Nat.cast_mul,Pi.zero_apply]
  ring

theorem restrict (i : Fin l) (W : Table (Clocks d × Store d)) :
    weight (stateAt d i) W =
      ∑ j : Fin d, ∑ k : Fin d, phaseRow i j * conj (phaseRow i k) * (d:ℂ)⁻¹ * W (row k) (row j) := by
  rw [weight,Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_prod_type (α₁ := Unit),Fintype.sum_unique]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (high j)]
  case h₀ =>
    intro b _ g
    simp [stateAt,Bridge.first,drive,Pulse.kick,start,outer,g]
  case h₁ => simp
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_prod_type (α₁ := Unit),Fintype.sum_unique]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (high k)]
  case h₀ =>
    intro b _ g
    simp [stateAt,Bridge.first,drive,Pulse.kick,start,outer,g]
  case h₁ => simp
  change stateAt d i (row j) (row k) * W (row k) (row j) = _
  simp only [stateAt,Bridge.first,drive,Pulse.kick,Function.comp_apply,rotates]
  simp only [row,start,outer,if_true,norm_amp,Fintype.card_fin]

def prediction (d : ℕ) (i : Fin l) :=
  (response (d+1)).output (emit (stateAt d i) send) (true,true)

theorem formula (d : ℕ) (i : Fin l) :
    prediction d i =
      ‖∑ j : Fin d, phaseRow i j‖^2 * (d:ℝ)⁻¹ * keep d * ((↑(d+1:ℕ):ℝ)⁻¹)^2 := by
  have e : weight (emit (stateAt d i) send) ((response (d+1)).E (true,true)) =
      ((∑ j : Fin d, phaseRow i j) * conj (∑ j : Fin d, phaseRow i j)) *
        (d:ℂ)⁻¹ * keep d * ((↑(d+1:ℕ):ℂ)⁻¹)^2 := by
    rw [← dual,restrict]
    simp only [measure,map_sum,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [prediction,Detector.output,e,mul_conj,normSq_eq_norm_sq]
  conv_rhs => rw [← ofReal_re (‖_‖ ^ 2 * _ * _ * _)]
  push_cast
  rfl

end Approximation
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
