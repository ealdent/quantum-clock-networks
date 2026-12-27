import Formal.ClockDatePrecisionMoment

/-!
Apply the variance inequality to the populated matched labels of a Fourier band. The resulting estimate holds uniformly over the rank.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DatePrecision
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open BandClock (band Site atom)
variable {d r m D : ℕ} {F L : Z → ℝ} {s : ℝ}
open Real
open ScheduleGap (leakage)
open QuadraticLadder (bow left Freq)
open ExchangeRead (shifted)
open PhaseAccuracy (twist)
variable {G : Z → ℝ} {t : ℝ} {u : Z → ℂ}
open BandClock (localClock)


theorem average (p : 0 < r) (f : Site d → ℝ) :
    ∑ x, f x*(band d r x x).re = (∑ i, f (i,i))/(d:ℝ) := by
  rw [Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _),BandClock.population p]
  · rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re,div_eq_mul_inv]
  intro j _ b
  have z : band d r (i,j) (i,j) = 0 :=
    Classical.byContradiction fun a => b (BandClock.present a).1.symm
  simp [z]

theorem deviation_band (p : 0 < r) (a : 0 < d) (D : ℕ) :
    deviation (band d r) (localClock d) (Freq d D) (center d / D) =
      variance d / D^2 := by
  rw [deviation,average p]
  have z (i : Fin d) :
      (Freq d D (i,i)-localClock d (i,i)-center d/D)^2 =
        ((bow i:ℝ)-center d)^2 / D^2 := by
    change ((i.val:ℝ)+(bow i:ℝ)/D-i.val-center d/D)^2 = _
    rw [add_sub_cancel_left,← sub_div,div_pow]
  simp_rw [z]
  rw [← sum_div,spread]
  rw [mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]

theorem guarantee (p : 0 < r) (q : r ≤ d) {T : Operator (Site d)} (g : Effect T)
    (w : probability T (shifted (localClock d) (band d r) t) = 1) (D : ℕ) :
    1-probability T (shifted (Freq d D) (band d r) t) ≤ t^2*(variance d/D^2) := by
  have z := sensitivity g (BandClock.source p q) w (Freq d D) (center d / D)
  rwa [deviation_band p (p.trans_le q)] at z

end ClockNetwork.DatePrecision
