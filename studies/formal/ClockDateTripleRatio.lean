import Formal.ClockDateTripleStrict

/-!
The limiting error ratio at unit ordered overlap has the same constant as the universal comparison for any two clocks at the same positive projector overlap up to one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateTriple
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
open DateEdges (basis level scale swing small special input dates)
variable {i j k : Fin d} {o : Fin d}
variable {q a : ℝ}
variable {l m r : Fin (n+1)}

open Filter Topology

theorem ratio_limit :
    Tendsto (fun n => optimal n (-1) / optimal n 1) atTop
      (𝓝 (3+2*Real.sqrt 2)) := by
  have u := DateEdges.tends (x:=1) (by norm_num)
  have v := DateEdges.tends (x:=-1) (by norm_num)
  have a : (1:ℝ)^2 / DateRisk.denom 1 ≠ 0 :=
    div_ne_zero (by norm_num) (DateRisk.bounds 1).ne'
  have h := v.div u a
  have b : (-1:ℝ)^2 / DateRisk.denom (-1) / (1^2 / DateRisk.denom 1) =
      3+2*Real.sqrt 2 := by
    norm_num [DateRisk.denom]
    linarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  rw [b] at h
  exact h

theorem ceiling (g : η ≤ 1) : DateRisk.denom η ≤ 3+2*Real.sqrt 2 := by
  have e : 3+2*Real.sqrt 2 = (1+Real.sqrt 2)^2 := by
    linarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  rw [e,DateRisk.denom]
  gcongr
  linarith

theorem universal (p : 0 < η) (g : η ≤ 1)
    (e : x ∈ DateEdges.possible η) (f : y ∈ DateEdges.possible η) :
    y/x ≤ 3+2*Real.sqrt 2 := by
  have a := (DateEdges.limits p.le e).1
  have b := (DateEdges.limits p.le f).2
  have t := DateRisk.bounds η
  have z : 0 < x := (div_pos (pow_pos p 2) t).trans_le a
  have k : 1 ≤ DateRisk.denom (-η) := by
    unfold DateRisk.denom
    nlinarith [Real.sqrt_nonneg (1+-η)]
  rw [div_le_iff₀ z]
  exact b.trans ((div_le_self (sq_nonneg _) k).trans
    (((div_le_iff₀ t).mp a).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (ceiling g) z.le)))

end ClockNetwork.DateTriple
