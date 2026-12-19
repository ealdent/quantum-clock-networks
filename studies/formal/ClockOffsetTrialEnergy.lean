import Formal.ClockOffsetTrialNorm

/-!
The wrong pointer pays only the initialization penalty
and five scalar edge differences. No extra energy is
spent on either source or an invalid flag.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
theorem step_exact (U : Operator X) (v w : X → ℂ) (x y : ℝ)
    (h : U v = w) (g : weight w = 1) :
    weight ((y:ℂ) • w - U ((x:ℂ) • v)) = (y-x)^2 := by
  rw [map_smul,h,← sub_smul,← Complex.ofReal_sub,smul_mass,Complex.normSq_ofReal,g,
    mul_one,sq]

variable (A B : Family (ZMod d) X) (q : Profile) (j : ZMod d) (p : Choice d)

theorem wrong_unit (l : Flags) (h : valid l) : weight (wrong A B j p l) = 1 := by
  rw [wrong,if_pos h,signal_unit]

theorem start_cost (h : j ≠ 0) :
    weight (residual A B p (mode A B q j p) .initial) = q.r^2 := by
  have g : initialState A B = answer A B p start := by
    simp [initialState,answer,start,valid,lag,record]
  rw [residual,g,orth_mode A B q j p start h,zero_smul,sub_zero,mode,smul_mass,
    Complex.normSq_ofReal,wrong_unit _ _ _ _ _ (Or.inl rfl),mul_one,sq]
  rfl

theorem mode_cost (h : j ≠ 0) : rowCost A B p (mode A B q j p) = q.level*q.size := by
  rw [rowCost,rules_sum,start_cost A B q j p h,← q.identity]
  have a : weight (residual A B p (mode A B q j p) .aFirst) = (q.a-q.r)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit _ _ _ _ _ (Or.inl rfl))
    simp [wrong,valid,lag,record,start,onlyA,first_signal]
  have b : weight (residual A B p (mode A B q j p) .bFirst) = (q.a-q.r)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit _ _ _ _ _ (Or.inl rfl))
    simp [wrong,valid,lag,record,start,onlyB,second_signal]
  have c : weight (residual A B p (mode A B q j p) .aSecond) = (q.c-q.a)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit _ _ _ _ _ (Or.inl rfl))
    simp [wrong,valid,lag,record,both,onlyB,first_signal,sub_eq_add_neg,add_comm]
  have d' : weight (residual A B p (mode A B q j p) .bSecond) = (q.c-q.a)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit _ _ _ _ _ (Or.inl rfl))
    simp [wrong,valid,lag,record,both,onlyA,second_signal]
  have e : weight (residual A B p (mode A B q j p) .compare) = (q.e-q.c)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩))
    simp [wrong,valid,lag,record,stored,both,read_signal]
  rw [a,b,c,d',e]
  simp [residual,mode,wrong,valid,show weight (0:Device d X → ℂ) = 0 by simp [weight]]
  ring

end ClockNetwork.Offset
