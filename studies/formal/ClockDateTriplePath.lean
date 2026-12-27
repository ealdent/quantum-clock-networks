import Formal.ClockDateTripleReturn

/-!
Each change of date in a product supplies exactly one signed factor. Matrix links between the ideal subspaces compose, so the power of that factor counts transitions.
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

def Y (o : Fin d) (u v : ℝ) := scale (basis d) (level (o,o)) u v

def gap (d : ℕ) (u v : ℝ) := (v^2-u^2)/d

theorem hop (o : Fin d) (u v : ℝ) (e : i ≠ j) :
    basis d i * (Y o u v * Y o u v) * basis d j = gap d u v • link o i j := by
  have h := DateEdges.dials o
  have z : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt o.isLt).ne'
  rw [Y,DateEdges.square h,DateEdges.scale,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    DateEdges.corners h,add_mul,Matrix.smul_mul,Matrix.smul_mul,h.apart i j e,smul_zero,zero_add,
    link,gap,smul_smul,div_mul_cancel₀ _ z]

theorem enter (o i j : Fin d) : basis d i * link o i j = link o i j := by
  rw [← same o i,chain]

theorem leave (o i j : Fin d) : link o i j * basis d j = link o i j := by
  rw [← same o j,chain]

theorem advance (o i : Fin d) (u v : ℝ) (e : j ≠ k) :
    link o i j * (Y o u v * Y o u v) * basis d k = gap d u v • link o i k := by
  calc
    _ = link o i j * (basis d j * (Y o u v * Y o u v) * basis d k) := by
      conv_rhs => rw [← mul_assoc,← mul_assoc,leave]
    _ = _ := by rw [hop o u v e,Matrix.mul_smul,chain]

def along (o : Fin d) (u v : ℝ) (i j : Fin d) := Y o u v * link o i j * Y o u v

theorem loop (o i : Fin d) (u v : ℝ) :
    along o u v i i = DateEdges.orbit o u v i := by
  rw [along,same,DateEdges.orbit_eq]
  rfl

theorem step (o i : Fin d) (u v : ℝ) (e : j ≠ k) :
    along o u v i j * DateEdges.orbit o u v k = gap d u v • along o u v i k := by
  rw [← loop,along,along,along,same]
  calc
    _ = Y o u v * (link o i j * (Y o u v * Y o u v) * basis d k) * Y o u v := by
      simp only [mul_assoc]
    _ = _ := by rw [advance o i u v e,Matrix.mul_smul,Matrix.smul_mul]

end ClockNetwork.DateTriple
