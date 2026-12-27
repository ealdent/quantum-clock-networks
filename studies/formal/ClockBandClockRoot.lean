import Formal.ClockFlatClockFamily

/-!
An equally spaced ladder of d levels. The node at
position j is the j-th power of a primitive d-th root.
Distinct levels therefore give distinct interpolation
points.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}

def tick (d : ℕ) := 2 * Real.pi / d
def root (d : ℕ) := spin (tick d)
def node (i : Fin d) := root d ^ i.val

theorem primitive (b : 0 < d) : IsPrimitiveRoot (root d) d := by
  have e : root d = Complex.exp (2 * (Real.pi:ℂ) * Complex.I / d) := by
    simp only [root,tick,spin,rotation,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast,mul_one]
    congr 1;ring
  rw [e]
  exact Complex.isPrimitiveRoot_exp d b.ne'

theorem injective : Function.Injective (node (d:=d)) := by
  intro i j h
  exact Fin.ext ((primitive (Nat.zero_lt_of_lt i.isLt)).pow_inj i.isLt j.isLt h)

theorem unit (i : Fin d) : ‖node i‖ = 1 := by
  rw [node,root,norm_pow,ToneRead.unit,one_pow]

theorem character (i : Fin d) (k : ℕ) :
    node i ^ k = spin ((k:ℝ) * i.val * tick d) := by
  rw [node,root,ToneRead.power,ToneRead.power,mul_assoc]

theorem cancel (i : Fin d) (k : ℕ) :
    node i ^ k * conj (node i ^ k) = 1 :=
  unit_cancel (φ:=fun j : Fin d => node j ^ k)
    (fun j => by rw [norm_pow,unit,one_pow]) i

theorem root_unit (d : ℕ) : ‖root d‖ = 1 := ToneRead.unit _
theorem root_cancel (d k : ℕ) : root d ^ k * conj (root d ^ k) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,root_unit,one_pow,one_pow,
    Complex.ofReal_one]

end ClockNetwork.BandClock
