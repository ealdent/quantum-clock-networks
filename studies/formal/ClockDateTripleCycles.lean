import Formal.ClockDateTriplePath

/-!
Close the product at its first date. The ordered two-date trace is a square. The ordered three-date trace is a cube and records the sign lost by the square.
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

def factor (n : ℕ) (x : ℝ) := swing n x / n

theorem law (p : 0 < n) (a : -1 ≤ x) (b : x < n) :
    gap (n+1) (small n x) (special n x) = factor n x := by
  obtain ⟨_,_,u,v⟩ := DateEdges.weights p a b
  rw [gap,u,v,Nat.cast_add,Nat.cast_one,factor]
  field_simp
  ring

theorem sharp (p : 0 < n) (a : -1 ≤ x) (b : x < n) (i : Fin (n+1)) :
    dates n x i * dates n x i = dates n x i := by
  simpa only [Flat,one_smul] using ((DateEdges.physical p a b).2.2 i).2.1

theorem back (p : 0 < n) (a : -1 ≤ x) (b : x < n) (e : l ≠ m) :
    dates n x l * dates n x m * dates n x l = (factor n x)^2 • dates n x l := by
  rw [DateEdges.dates]
  conv_lhs => lhs; lhs; rw [← loop]
  rw [step _ _ _ _ e,Matrix.smul_mul,step _ _ _ _ e.symm,
    loop,smul_smul,law p a b,pow_two]

theorem close (g : A*A = A) (B : Mat Z) :
    (A*B).trace = (A*B*A).trace := by rw [Matrix.trace_mul_cycle,g]

theorem pair (p : 0 < n) (a : -1 ≤ x) (b : x < n) (e : l ≠ m) :
    (dates n x l * dates n x m).trace = ((factor n x)^2 : ℝ) := by
  rw [close (sharp p a b l),back p a b e,Matrix.trace_smul,
    ((DateEdges.physical p a b).2.2 l).1.normalized,Complex.real_smul,mul_one]

theorem triangle (p : 0 < n) (a : -1 ≤ x) (b : x < n)
    (e : l ≠ m) (f : m ≠ r) (g : r ≠ l) :
    (dates n x l * dates n x m * dates n x r).trace = ((factor n x)^3 : ℝ) := by
  have t : dates n x l * dates n x m * dates n x r * dates n x l =
      (factor n x)^3 • dates n x l := by
    rw [DateEdges.dates]
    conv_lhs => lhs; lhs; lhs; rw [← loop]
    rw [step _ _ _ _ e,Matrix.smul_mul,step _ _ _ _ f,Matrix.smul_mul,Matrix.smul_mul,
      step _ _ _ _ g,loop,smul_smul,smul_smul,law p a b,pow_succ,pow_two]
  rw [mul_assoc,close (sharp p a b l),← mul_assoc,t,Matrix.trace_smul,
    ((DateEdges.physical p a b).2.2 l).1.normalized,Complex.real_smul,mul_one]

end ClockNetwork.DateTriple
