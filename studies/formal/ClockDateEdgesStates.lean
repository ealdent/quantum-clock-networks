import Formal.ClockDateEdgesScale

/-!
When the mean squared amplitude is one the filtered dates are again rank-one density matrices. Their total projector overlap depends on two numbers only.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

structure Amplitudes (d : ℕ) (u v : ℝ) : Prop where
  nonempty : 0 < d
  plain : 0 ≤ u
  peak : 0 ≤ v
  norm : avg d (u^2) (v^2) = 1

def list (P : I → Mat Z) (J : Mat Z) (u v : ℝ) (i : I) :=
  scale P J u v * P i * scale P J u v

theorem twice (h : Dials P J) (a : Amplitudes (Fintype.card I) u v) (i : I) :
    P i * (scale P J u v * scale P J u v) * P i = P i := by
  rw [square h,compress h,a.norm,one_smul]

theorem state (h : Dials P J) (a : Amplitudes (Fintype.card I) u v) (i : I) :
    State (list P J u v i) := by
  have e := (positive h a.plain a.peak).isHermitian.eq
  constructor
  · simpa only [list,e] using
      (h.states i).positive.mul_mul_conjTranspose_same (scale P J u v)
  have t := congrArg Matrix.trace (twice h a i)
  rw [Matrix.trace_mul_cycle,h.proj i,Matrix.trace_mul_comm,(h.states i).normalized] at t
  rw [list,Matrix.trace_mul_cycle,t]

theorem flat (h : Dials P J) (a : Amplitudes (Fintype.card I) u v) (i : I) :
    Flat 1 (list P J u v i) := by
  let Y := scale P J u v
  rw [Flat,one_smul,list]
  calc
    _ = Y * (P i * (Y * Y) * P i) * Y := by simp only [Y,mul_assoc]
    _ = _ := by rw [show P i * (Y*Y) * P i = _ from twice h a i]

theorem sum (h : Dials P J) (u v : ℝ) :
    base (list P J u v) = scale P J (u^2) (v^2) := by
  unfold base list
  rw [← sum_mul,← mul_sum,← base,right h,square h]

theorem overlap (h : Dials P J) (a : Amplitudes (Fintype.card I) u v) :
    TickLimit.cross (list P J u v) =
      ((Fintype.card I:ℝ)-1)*(u^2)^2 + (v^2)^2 - Fintype.card I := by
  have p : DateRisk.Family (list P J u v) := by
    refine ⟨fun i => (state h a i).positive,fun i => ?_⟩
    simpa only [Flat,one_smul] using flat h a i
  rw [← DateRisk.pair_sum p,DateRisk.loss,sum h,square h,
    trace h,total_scale h a.nonempty,a.norm,mul_one]

end ClockNetwork.DateEdges
