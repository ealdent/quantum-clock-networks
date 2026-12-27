import Formal.ClockScheduleGapRoots

/-!
Every coherent Fourier-band entry has magnitude at least one over d squared. The bound applies simultaneously to every cross-residue pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}
variable {A : Fin m → Fin d → ℂ} {k l : Fin d}
variable {a b c f : ℂ} {B : ℝ}
variable {G : Fin d → ℝ} {u v w y' : Fin d} {τ : Fin m → ℝ} {N D : ℕ}
open QuadraticLadder (left)
variable {L : ℕ}


theorem strength (p : 0 < r) (q : 0 < m) (h : d = r*m) (e : k.val%m ≠ l.val%m) :
    1 ≤ (d:ℝ)^2*‖band d r (k,k) (l,l)‖ := by
  let z := BandMaximum.ratio k l
  have v : ‖z‖ = 1 := by
    simp [z,BandMaximum.ratio,BandClock.unit]
  have y : z^r ≠ 1 := by
    rw [Ne,BandMaximum.power,BandMaximum.band_root p q h,BandMaximum.band_root p q h,
      BandMaximum.same q]
    exact e
  have x : (z^r)^m = 1 := by
    rw [← pow_mul,← h,BandMaximum.power]
    have u (i : Fin d) : BandClock.node i ^ d = 1 := by
      rw [BandClock.node,← pow_mul,mul_comm i.val d,pow_mul,
        (BandClock.primitive (h.symm ▸ Nat.mul_pos p q)).pow_eq_one,one_pow]
    rw [u,u]
  have a : 0 < d := h.symm ▸ Nat.mul_pos p q
  rw [BandMaximum.entry,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by unfold BandClock.amount;positivity : 0 < BandClock.amount d r),← mul_assoc,
    show (d:ℝ)^2*BandClock.amount d r = (m:ℝ) by
      rw [BandClock.amount,h,Nat.cast_mul]; field_simp]
  exact geom q v x y

theorem weight (p : 0 < r) (q : 0 < m) (h : d = r*m) (e : k.val%m ≠ l.val%m) :
    1 ≤ (d:ℝ)^4 * BentMaximum.weightAt r k l := by
  have b := pow_le_pow_left₀ zero_le_one (strength p q h e) 2
  rw [one_pow,mul_pow,← pow_mul] at b
  exact b

end ClockNetwork.ScheduleGap
