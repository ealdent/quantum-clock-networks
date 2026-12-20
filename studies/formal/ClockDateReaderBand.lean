import Formal.ClockDateReaderTwoSided

/-!
Every shifted Fourier band of rank r is uniform on its support. The same measurement construction therefore applies to arbitrary schedules and arbitrary local shifts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open BandClock (band Site atom)
variable {d r m D : ℕ} {F L : Z → ℝ} {s : ℝ}


theorem rotated {z : Z → ℂ} (p : UnitPhases z) (h : Flat c ρ) :
    Flat c (rotate z ρ) := by
  unfold Flat
  have a : c • ρ * ρ = ρ := h
  calc
    _ = rotate z (c • ρ * ρ) := by
      ext i j : 1
      simp only [rotate,Matrix.mul_apply,Matrix.smul_apply,Complex.real_smul,mul_sum,sum_mul]
      refine sum_congr rfl fun k _ => ?_
      linear_combination z i * (c:ℂ) * ρ i k * ρ k j * conj (z j) * unit_cancel p k
    _ = _ := by rw [a]

theorem packet (q : r ≤ d) (k : Fin r) :
    ((r:ℝ) • band d r) * ray (atom d k.val) = ray (atom d k.val) := by
  have a : (r:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  have z : ((r:ℝ) • band d r).mulVec (atom d k.val) = atom d k.val := by
    rw [Matrix.smul_mulVec]
    change (r:ℝ) • op (band d r) (atom d k.val) = _
    rw [BandClock.eigen q k]
    funext i
    simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_natCast,smul_eq_mul,
      ← mul_assoc,mul_inv_cancel₀ a,one_mul]
  rw [ray,Matrix.mul_vecMulVec,z]

theorem uniform (q : r ≤ d) : Flat r (band d r) := by
  let B := (r:ℝ) • band d r
  change B * band d r = _
  have y (k : Fin r) : B * ray (atom d k.val) = ray (atom d k.val) := packet q k
  simp only [band,Matrix.mul_sum,Matrix.mul_smul,y]

theorem dates (q : r ≤ d) (G : Fin d → ℝ) (τ : Fin m → ℝ) (x : Fin m) :
    Flat r (ScheduleGap.dates r G τ x) :=
  rotated (fun _ => ToneRead.unit _) (uniform q)

end ClockNetwork.DateReader
