import Formal.ClockDateEdgesPeak

/-!
A positive operator acts by v on the distinguished level and by u on the rest of the occupied space. Its compression to any ideal date is scalar.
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

def scale (P : I → Mat Z) (J : Mat Z) (u v : ℝ) :=
  u • base P + (v-u) • J

def avg (d : ℕ) (u v : ℝ) := u+(v-u)*(d:ℝ)⁻¹

theorem positive (h : Dials P J) (p : 0 ≤ u) (q : 0 ≤ v) :
    (scale P J u v).PosSemidef := by
  convert ((remaining h).smul p).add (h.single.positive.smul q) using 1
  unfold scale
  module

theorem square (h : Dials P J) (u v : ℝ) :
    scale P J u v * scale P J u v = scale P J (u^2) (v^2) := by
  simp only [scale,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,full h,
    h.active,h.fixed,other h]
  module

theorem left (h : Dials P J) (u v : ℝ) :
    base P * scale P J u v = scale P J u v := by
  rw [scale,mul_add,Matrix.mul_smul,Matrix.mul_smul,full h,h.active]

theorem right (h : Dials P J) (u v : ℝ) :
    scale P J u v * base P = scale P J u v := by
  rw [scale,add_mul,Matrix.smul_mul,Matrix.smul_mul,full h,other h]

theorem compress (h : Dials P J) (u v : ℝ) (i : I) :
    P i * scale P J u v * P i = avg (Fintype.card I) u v • P i := by
  rw [scale,mul_add,Matrix.mul_smul,Matrix.mul_smul,corners h,add_mul,
    Matrix.smul_mul,Matrix.smul_mul,h.proj,h.equal,avg,add_smul,mul_smul]

theorem trace (h : Dials P J) (u v : ℝ) :
    (scale P J u v).trace.re = ((Fintype.card I:ℝ)-1)*u+v := by
  simp only [scale,Matrix.trace_add,Matrix.trace_smul,count h,h.single.normalized,
    Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,Complex.natCast_re,Complex.one_re]
  ring

theorem total_scale (h : Dials P J) (b : 0 < Fintype.card I) (u v : ℝ) :
    (scale P J u v).trace.re = Fintype.card I * avg (Fintype.card I) u v := by
  rw [trace h,avg]
  field_simp
  ring

end ClockNetwork.DateEdges
