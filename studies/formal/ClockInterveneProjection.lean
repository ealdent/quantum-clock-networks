import Formal.ClockInterveneAlmost

/-! Only the matching branch contributes to the coincidence rate. A spare meter is still an output of the experiment and always gives a no here. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Approximation
open scoped Classical
open Bridge Harmonics
variable {m d l : ℕ} (g : Design m d)
def row (i : Fin d) : Port m × Store d := (high g i,(),i)

theorem align_high (i : Fin d) :
    aligned m (high g i,high g i) = amp (Fin m) * amp (Fin m) := by
  simp [aligned,high,twin,wavePair,order]

theorem align_low (i : Fin d) : aligned m (high g i,low g) = 0 := by
  simp [aligned,high,twin,low,wavePair,order,g.separate]

theorem measure [NeZero m] (i j : Fin d) :
    adjoint (send g) ((response m).E (true,true)) (row g i) (row g j) =
    (g.keep:ℂ)*((↑m:ℂ)⁻¹)^2 := by
  rw [event,adjoint,Fintype.sum_option]
  have v (a : Fin d) :
      ∑ b, ∑ c, send g (row g j).2 c (some a) * conj (send g (row g i).2 b (some a)) *
        outer (aligned m) ((row g i).1,b) ((row g j).1,c) = 0 := by
    refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    by_cases h : b = low g
    · simp [row,h,outer,align_low]
    simp [row,send,h]
  rw [sum_eq_zero (fun a _ => v a)]
  rw [add_zero,sum_eq_single (high g i)]
  case h₀ =>
    intro b _ ne
    simp [row,send,ne]
  case h₁ => simp
  rw [sum_eq_single (high g j)]
  case h₀ =>
    intro b _ ne
    simp [row,send,ne]
  case h₁ => simp
  simp only [row,send,if_true,outer,align_high,conj_ofReal,map_mul]
  have e : (Real.sqrt (g.keep):ℂ) * ↑(Real.sqrt (g.keep)) = g.keep := by
    rw [← ofReal_mul,Real.mul_self_sqrt g.interval.1]
  have b : amp (Fin m) * conj (amp (Fin m)) = ((↑m:ℂ)⁻¹) := by
    simp only [norm_amp,Fintype.card_fin]
  rw [← b,← e]
  ring

def phaseRow (i : Fin l) (j : Fin d) := Ladder.mode m i.val ^ (g.place j).val
def stateAt (i : Fin l) :=
  Bridge.first P Q 0 0 (tick m) (outer (start g)) (i,i)

theorem rotates (i : Fin l) (j : Fin d) :
    Pulse.wave (phase (fun x : Port m × Store d => P x.1 + (0:Unit → ℝ) x.2.1)
        (fun x => Q x.1 + (0:Unit → ℝ) x.2.1) (tick m) (i,i) (row g j)) =
      phaseRow g i j := by
  rw [phaseRow,Ladder.powers,Ladder.mode]
  congr 1
  simp only [phase,row,P,Q,tick,high,twin,Nat.cast_mul,Pi.zero_apply]
  ring

theorem restrict (i : Fin l) (W : Table (Port m × Store d)) :
    weight (stateAt g i) W =
      ∑ j : Fin d, ∑ k : Fin d, phaseRow g i j * conj (phaseRow g i k) * (d:ℂ)⁻¹ * W (row g k) (row g j) := by
  rw [weight,Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_prod_type (α₁ := Unit),Fintype.sum_unique]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (high g j)]
  case h₀ =>
    intro b _ ne
    simp [stateAt,Bridge.first,drive,Pulse.kick,start,outer,ne]
  case h₁ => simp
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_prod_type (α₁ := Unit),Fintype.sum_unique]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (high g k)]
  case h₀ =>
    intro b _ ne
    simp [stateAt,Bridge.first,drive,Pulse.kick,start,outer,ne]
  case h₁ => simp
  change stateAt g i (row g j) (row g k) * W (row g k) (row g j) = _
  simp only [stateAt,Bridge.first,drive,Pulse.kick,Function.comp_apply,rotates]
  simp only [row,start,outer,if_true,norm_amp,Fintype.card_fin]

def prediction [NeZero m] (i : Fin l) :=
  (response m).output (emit (stateAt g i) (send g)) (true,true)

theorem formula [NeZero m] (i : Fin l) :
    prediction g i =
      ‖∑ j : Fin d, phaseRow g i j‖^2 * (d:ℝ)⁻¹ * g.keep * ((↑m:ℝ)⁻¹)^2 := by
  have e : weight (emit (stateAt g i) (send g)) ((response m).E (true,true)) =
      ((∑ j : Fin d, phaseRow g i j) * conj (∑ j : Fin d, phaseRow g i j)) *
        (d:ℂ)⁻¹ * g.keep * ((↑m:ℂ)⁻¹)^2 := by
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
