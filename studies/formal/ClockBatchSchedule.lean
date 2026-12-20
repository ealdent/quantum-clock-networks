import Formal.ClockBatchColumns

/-!
Each preparation gets its own requested signed delay.
The common diagonal phase includes any unknown starting
time. Explicitly recover the family of shifted states
and the earlier two-input convention.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def schedule (F : Z → ℝ) (s : I → ℝ) (f : Bool) (d : Z → ℂ) (k : I) (i : Z) :=
  d i * ToneRead.spin (F i * ToneRead.signed f (s k))

def chance (M : Operator (I → Z)) (F : Z → ℝ) (ρ : Mat Z) (s : I → ℝ)
    (d : Z → ℂ) (f : Bool) := probability M (input ρ (schedule F s f d))

def start (F : Z → ℝ) (t : ℝ) (d : Z → ℂ) := d * ExchangeRead.phase F t

omit [Fintype I] [Fintype Z] in
theorem unit (F : Z → ℝ) (s : I → ℝ) (f : Bool) (g : UnitPhases d) :
    Unit (schedule F s f d) := by
  intro k i
  rw [schedule,norm_mul,g,ToneRead.unit,one_mul]

omit [Fintype Z] in
theorem unit_start (F : Z → ℝ) (t : ℝ) (g : UnitPhases d) : UnitPhases (start F t d) :=
  fun i => by rw [start,Pi.mul_apply,norm_mul,g,Epoch.unit F t,one_mul]

omit [Fintype Z] in
theorem origin (F : Z → ℝ) (ρ : Mat Z) (s : I → ℝ) (d : Z → ℂ) (t : ℝ)
    (f : Bool) (x y : I → Z) :
    input ρ (schedule F s f (start F t d)) x y =
      ∏ k, ExchangeRead.shifted F (rotate d ρ) (t+ToneRead.signed f (s k)) (x k) (y k) := by
  rw [entries]
  refine prod_congr rfl fun k _ => ?_
  simp only [schedule,start,Pi.mul_apply,ExchangeRead.shifted,ExchangeRead.phase,rotate,
    mul_add,ToneRead.add,map_mul]
  ring

omit [Fintype Z] in
theorem pair (F : Z → ℝ) (ρ : Mat Z) (d : Z → ℂ) (t s : ℝ)
    (f : Bool) (x y : Bool → Z) :
    input ρ (schedule F (fun k : Bool => if k then s else 0) f (start F t d)) x y =
    ExchangeRead.twins F (rotate d ρ) t s f (x false,x true) (y false,y true) := by
  rw [origin,Fintype.prod_bool,ExchangeRead.twins,Matrix.kronecker_apply]
  have p : ToneRead.signed f 0 = 0 := by cases f <;> simp [ToneRead.signed]
  simp only [Bool.false_eq_true,if_true,if_false,p,add_zero]
  exact mul_comm ..

end ClockNetwork.Batch
