import Formal.ClockOffsetTrialNorm

/-!
An orthogonal input pays only the initialization penalty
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

variable (A B : Family (ZMod d) X) (q : Profile) (v : Device d X → ℂ) (p : Choice d)

variable (hv : weight v = 1)
include hv
theorem wrong_unit (l : Flags) (h : valid l) : weight (carry A B p l v) = 1 :=
  (carry_norm A B p l h v).trans hv

theorem start_cost (h : dot (initialState A B) v = 0) :
    weight (residual A B p (mode A B q v p) .initial) = q.r^2 := by
  have g : initialState A B = answer A B p start := by
    simp [initialState,answer,start,valid,lag,record]
  rw [residual,g,orth_mode A B q v p start h,zero_smul,sub_zero,mode,smul_mass,
    Complex.normSq_ofReal,wrong_unit A B v p hv _ (Or.inl rfl),mul_one,sq]
  rfl

theorem mode_cost (h : dot (initialState A B) v = 0) : rowCost A B p (mode A B q v p) = q.level*q.size := by
  rw [rowCost,rules_sum,start_cost A B q v p hv h,← q.identity]
  have a : weight (residual A B p (mode A B q v p) .aFirst) = (q.a-q.r)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit A B v p hv _ (Or.inl rfl))
    rfl
  have b : weight (residual A B p (mode A B q v p) .bFirst) = (q.a-q.r)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit A B v p hv _ (Or.inl rfl))
    rfl
  have c : weight (residual A B p (mode A B q v p) .aSecond) = (q.c-q.a)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit A B v p hv _ (Or.inl rfl))
    exact commute_apply _ _ (disjoint A B p) v
  have d' : weight (residual A B p (mode A B q v p) .bSecond) = (q.c-q.a)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit A B v p hv _ (Or.inl rfl))
    rfl
  have e : weight (residual A B p (mode A B q v p) .compare) = (q.e-q.c)^2 := by
    rw [residual,mode,mode]
    refine step_exact _ _ _ _ _ ?_ (wrong_unit A B v p hv _ (Or.inr ⟨rfl,rfl⟩))
    rfl
  rw [a,b,c,d',e]
  simp [residual,mode,carry,show weight (0:Device d X → ℂ) = 0 by simp [weight]]
  ring

end ClockNetwork.Offset
