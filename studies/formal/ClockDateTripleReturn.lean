import Formal.ClockDateEdgesExtrema

/-!
Compress an ideal time projector back to the special energy level. The reverse compression and the forward one coincide in their scalar because both projections are rank one.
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
variable {Y : Mat Z} {q a : ℝ}

theorem compress (A : Mat Z) (z : Z) :
    level z * A * level z = A z z • level z := by
  ext i j
  simp only [DateEdges.level,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,
    Matrix.diagonal_apply,smul_eq_mul]
  by_cases u : i = z <;> by_cases v : j = z <;> simp [u,v]
  aesop

theorem population (o i : Fin d) :
    level (o,o) * basis d i * level (o,o) = ((d:ℝ)⁻¹) • level (o,o) := by
  rw [compress,(DateEdges.readings (Nat.zero_lt_of_lt o.isLt)).populations,
    BandClock.population (by decide : 0 < 1)]
  ext x y
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,smul_eq_mul]

def link (o i j : Fin d) := (d:ℝ) • (basis d i * level (o,o) * basis d j)

theorem same (o i : Fin d) : link o i i = basis d i := by
  rw [link,(DateEdges.dials o).equal,Fintype.card_fin,smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.zero_lt_of_lt o.isLt).ne'),one_smul]

theorem chain (o i j k : Fin d) : link o i j * link o j k = link o i k := by
  have h := DateEdges.dials o
  have e : basis d i * level (o,o) * basis d j * (basis d j * level (o,o) * basis d k)
      = basis d i * (level (o,o) * basis d j * level (o,o)) * basis d k := by
    simp only [mul_assoc]
    rw [← mul_assoc (basis d j),h.proj]
  rw [link,link,link,Matrix.smul_mul,Matrix.mul_smul,e,population,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul]
  rw [smul_smul]
  have t : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt o.isLt).ne'
  field_simp

end ClockNetwork.DateTriple
