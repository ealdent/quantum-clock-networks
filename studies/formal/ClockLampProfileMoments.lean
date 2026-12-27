import Formal.ClockLampProfileRealize

/-!
Retain one additional real moment per bin after the first.
The previously imposed 745 constraints already force the
total signed lamp difference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

open scoped ComplexConjugate
abbrev MomentSpace (n : ℕ) := (↥labels → ℂ) × (Fin n → ℝ)

def point (a t : ℝ) (k : Fin (n+1)) : MomentSpace n × ℝ :=
  ((FiniteDial.point (gap a) t,fun j => if k = j.succ then signal B W a t else 0),1)

theorem size (n : ℕ) : Module.finrank ℝ (MomentSpace n × ℝ) = 745+n := by
  have t : labels.card = 372 := by simpa using FiniteDial.count
  simp [MomentSpace,Module.finrank_prod,Module.finrank_pi_fintype,Complex.finrank_real_complex,t]
  omega

def sums (g : A → Fin (n+1)) := ∑ i, R.prob i • point B W a (R.time i) (g i)

theorem bin_sum (g : A → Fin (n+1)) (j : Fin n) :
    (sums B W R g).1.2 j = collect g (LampCut.delta B W R) j.succ := by
  simp only [sums,point,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    sum_apply,Pi.smul_apply,smul_eq_mul,collect,sum_filter,factor,mul_ite,mul_zero]

theorem recover (s : SymmetricOp K) {D : Rule levels a Y}
    (g : A → Fin (n+1)) (k : Y → Fin (n+1))
    (h : sums B W R g = sums B W D k) :
    collect g (LampCut.delta B W R) = collect k (LampCut.delta B W D) := by
  refine missing 0 ?_ ?_
  · rw [preserves,preserves,blind B W s R,blind B W s D]
  intro i t
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero t
  rw [← bin_sum,← bin_sum,h]

end ClockNetwork.LampProfile
