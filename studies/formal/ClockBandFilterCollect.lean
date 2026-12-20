import Formal.ClockBandFilterBessel

/-!
Collect linear amplitudes into an operator whose mean
is their total squared modulus. The corresponding matrix
entries also expose which labels can interfere.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}


def collect (U : I → Form Z) : Operator Z where
  toFun v := ∑ i, U i v • OrbitRead.vector (U i)
  map_add' v w := by simp only [map_add,add_smul,sum_add_distrib]
  map_smul' c v := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul,mul_smul,smul_sum]

theorem bilinear (U : I → Form Z) (v w : Z → ℂ) :
    dot v (collect U w) = ∑ i, U i w * conj (U i v) := by
  have e : collect U w = Register.expand (fun i => OrbitRead.vector (U i)) (fun i => U i w) :=
    (Register.expand_eq _ _).symm
  rw [e,Register.right_sum]
  exact sum_congr rfl fun _ _ => by rw [← dual (OrbitRead.vector _),represent]

theorem matrix (U : I → Form Z) (i j : Z) :
    mat (collect U) i j = ∑ k, U k (Meter.ket j) * conj (U k (Meter.ket i)) := by
  rw [Abstain.cell,bilinear]

theorem self (U : I → Form Z) : SymmetricOp (collect U) := by
  intro v w
  rw [bilinear,← dual w,bilinear,map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul,starRingEnd_self_apply,mul_comm]

theorem mean_sum (U : I → Form Z) (v : Z → ℂ) :
    mean (collect U) v = ∑ i, Complex.normSq (U i v) := by
  simp only [mean,bilinear,Complex.mul_conj,Complex.re_sum,Complex.ofReal_re]

theorem lower (U : I → Form Z) (v : Z → ℂ) : 0 ≤ mean (collect U) v := by
  rw [mean_sum]
  exact sum_nonneg fun _ _ => Complex.normSq_nonneg _

end ClockNetwork.BandFilter
