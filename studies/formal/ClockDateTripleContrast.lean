import Formal.ClockDateTripleCycles

/-!
A binary pure-state comparison uses only the squared overlap. On the support of the difference D, the two possible eigenvalues are opposite and have common magnitude t.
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

variable {t : ℝ}

theorem cubic (a : A*A = A) (b : B*B = B)
    (p : A*B*A = q • A) (r : B*A*B = q • B) (e : t^2 = 1-q) :
    (A-B)*(A-B)*(A-B) = t^2 • (A-B) := by
  calc
    _ = A*A*A - A*A*B - A*B*A + A*B*B - B*A*A + B*A*B + B*B*A - B*B*B := by
      noncomm_ring
    _ = _ := by
      rw [mul_assoc A B B,mul_assoc B A A,a,b,a,b,p,r,e]
      module

theorem traces (h : State A) (g : State B) (a : A*A = A) (b : B*B = B)
    (p : (A*B).trace.re = q) (e : t^2 = 1-q) :
    (A-B).trace.re = 0 ∧ ((A-B)*(A-B)).trace.re = 2*t^2 := by
  rw [Matrix.trace_sub,h.normalized,g.normalized,sub_self,Complex.zero_re]
  refine ⟨rfl,?_⟩
  rw [sub_mul,mul_sub,mul_sub,a,b,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_comm B,h.normalized,g.normalized,Complex.sub_re,Complex.sub_re,
    Complex.sub_re,p,e,Complex.one_re]
  ring

def plus (D : Mat Z) (t : ℝ) := ((2*t^2)⁻¹) • (D*D + t • D)

theorem eigen (u : 0 < t) (e : D*D*D = t^2 • D) :
    plus D t * D = t • plus D t := by
  rw [plus,Matrix.smul_mul,add_mul,e,Matrix.smul_mul]
  have z := u.ne'
  module

theorem projects (u : 0 < t) (e : D*D*D = t^2 • D) :
    plus D t * plus D t = plus D t := by
  conv_lhs => rhs; unfold plus
  rw [Matrix.mul_smul,mul_add,← mul_assoc,Matrix.mul_smul,eigen u e,Matrix.smul_mul,
    eigen u e,← add_smul,smul_smul,smul_smul]
  field_simp
  module

end ClockNetwork.DateTriple
