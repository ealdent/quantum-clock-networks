import LapseFirstAverage

/-! # Exact spatial derivative of the antisymmetric insertion -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {l m : R} (P : Patch l m)

open Band (r r_pos)
def residualC (i : Fin 3) (n : ℕ) :=
  let t := rotor P.b
  chart.d i P.w * (co t n + co t (n+1)) + speed t i * P.S n

def residualS (i : Fin 3) (n : ℕ) :=
  let t := rotor P.b
  chart.d i P.w * (si t n + si t (n+1)) - speed t i * P.C n

theorem grad_C (i : Fin 3) (n : ℕ) :
    chart.d i (cx P n) = residualC P i n - ((n:R)+1)*speed (rotor P.b) i*sx P n := by
  simp only [cx,sx,Patch.C,Patch.S,residualC,map_add,Derivation.leibniz,smul_eq_mul,
    (harmonic (rotor P.b) i n).1,(harmonic (rotor P.b) i (n+1)).1,Nat.cast_succ]
  ring

theorem grad_S (i : Fin 3) (n : ℕ) :
    chart.d i (sx P n) = residualS P i n + ((n:R)+1)*speed (rotor P.b) i*cx P n := by
  simp only [cx,sx,Patch.C,Patch.S,residualS,map_add,Derivation.leibniz,smul_eq_mul,
    (harmonic (rotor P.b) i n).2,(harmonic (rotor P.b) i (n+1)).2,Nat.cast_succ]
  ring

def cross (A : R →ₗ[ℝ] ℝ) (p q : R) := A p • q - A q • p

def probe (A : R →ₗ[ℝ] ℝ) (n : ℕ) :=
  (1 / r n) • cross A (sx P n) (cx P n)

def rest (A : R →ₗ[ℝ] ℝ) (i : Fin 3) (n : ℕ) :=
  (1 / r n) • (A (sx P n) • residualC P i n - A (cx P n) • residualS P i n)

theorem grad_probe (A : R →ₗ[ℝ] ℝ) (i : Fin 3) (x : Point) (n : ℕ) :
    eval x (chart.d i (probe P A n)) =
      eval x (rest P A i n) + (-eval x (speed (rotor P.b) i)) * kernelCoeff P A x n := by
  have e (c : ℝ) (f : R) : chart.d i (c • f) = c • chart.d i f :=
    (chart.d i).toLinearMap.map_smul _ _
  simp only [probe,cross,rest,e,map_smul,map_sub,grad_C,grad_S,map_add,map_mul,smul_eq_mul,
    map_natCast,map_one,kernelCoeff]
  have hr := r_pos n
  unfold r at *
  field_simp
  ring

#print axioms grad_C
#print axioms grad_S
#print axioms grad_probe

end ADM.LapseShell.First
