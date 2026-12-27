import Formal.ClockDateEdgesLevel

/-!
Realize the required orthogonal dials on a pair of regular complementary clocks with total energy d−1. The ideal dates are centered for consistency with the perturbed-clock example.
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

theorem readings (p : 0 < d) : TickLimit.Readings (band d 1) (basis d) :=
  ScheduleGap.readings (by decide : 0 < 1) p (by simp) (FlatClock.first d) DatePrecision.date

theorem separate (p : 0 < d) : TickLimit.Apart (basis d) :=
  DatePrecision.apart (by decide : 0 < 1) p (by simp)

theorem diagonal (p : 0 < d) : base (basis d) = TickLimit.pinned (base (basis d)) := by
  have u := BandMaximum.threshold (by decide : 0 < 1) p (show d = 1*d by simp)
  exact TickLimit.tight (readings p) (separate p) (by rw [Fintype.card_fin]; exact u.2.le)

theorem entry (o : Fin d) : base (basis d) (o,o) (o,o) = 1 := by
  have p := Nat.zero_lt_of_lt o.isLt
  change TickLimit.sumState (basis d) _ _ = _
  rw [TickLimit.diagonal (readings p),Fintype.card_fin,BandClock.population (by decide : 0 < 1)]
  exact mul_inv_cancel₀ (by exact_mod_cast p.ne')

theorem pin_times {z : Z} (w : A = TickLimit.pinned A) (g : A z z = 1) :
    A * level z = level z := by
  rw [w,TickLimit.pinned,level,Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : x = z
  · simp [h,g]
  simp [h]

theorem dials (o : Fin d) : Dials (basis d) (level (o,o)) := by
  have p := Nat.zero_lt_of_lt o.isLt
  refine ⟨(readings p).state,fun i => ?_,separate p,
    state_level _,fixed _,?_,fun i => ?_⟩
  · have t : Flat 1 (basis d i) := by
      simpa only [Nat.cast_one] using DateReader.dates (show 1 ≤ d from p)
        (FlatClock.first d) (DatePrecision.date (m:=d)) i
    simpa only [Flat,one_smul] using t
  · exact pin_times (diagonal p) (entry o)
  · ext x y
    rw [select,Matrix.smul_apply,Complex.real_smul,Fintype.card_fin,
      Complex.ofReal_inv,Complex.ofReal_natCast,single_level]

end ClockNetwork.DateEdges
