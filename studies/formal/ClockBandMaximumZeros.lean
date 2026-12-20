import Formal.ClockBandMaximumRoots

/-!
Compute the precise zero pattern of a Fourier band. Distinct matched labels lose coherence precisely when their indices agree modulo m.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}


def ratio (i j : Fin d) := node i * conj (node j)

theorem power (i j : Fin d) (n : ℕ) :
    ratio i j ^ n = 1 ↔ node i ^ n = node j ^ n := by
  rw [ratio,mul_pow,← map_pow]
  constructor
  · intro k
    have q := congrArg (fun z => node j ^ n * z) k
    dsimp only at q
    rwa [mul_left_comm,BandClock.cancel,mul_one,mul_one] at q
  intro h
  rw [h,BandClock.cancel]

theorem entry (r : ℕ) (i j : Fin d) :
    band d r (i,i) (j,j) =
      (BandClock.amount d r:ℂ) * ∑ k ∈ range r, ratio i j ^ k := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [band,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
    BandClock.diagonal,ratio,mul_pow,map_pow,mul_sum]

theorem zero (p : 0 < r) (q : 0 < m) (h : d = r*m) (e : i ≠ j) :
    band d r (i,i) (j,j) = 0 ↔ i.val%m = j.val%m := by
  have a : 0 < d := h.symm ▸ Nat.mul_pos p q
  have b : (BandClock.amount d r:ℂ) ≠ 0 := by unfold BandClock.amount;positivity
  have k : ratio i j ≠ 1 := by
    intro g
    apply e
    apply BandClock.injective
    simpa using (power i j 1).mp (by simpa using g)
  rw [entry,mul_eq_zero,or_iff_right b,← mul_right_inj' (sub_ne_zero.mpr k),mul_zero,
    mul_geom_sum,sub_eq_zero,power,band_root p q h,band_root p q h,same q]

theorem live (p : 0 < r) (q : 0 < m) (h : d = r*m) (e : i.val%m ≠ j.val%m) :
    band d r (i,i) (j,j) ≠ 0 :=
  mt (zero p q h (show i ≠ j from fun k => e (by rw [k]))).mp e

end ClockNetwork.BandMaximum
