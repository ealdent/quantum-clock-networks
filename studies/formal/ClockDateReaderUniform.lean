import Formal.ClockDateReaderLocal

/-!
A density matrix uniform on a subspace becomes its projector after multiplication by the subspace dimension. This also bounds every one-dimensional overlap.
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


def Flat (c : ℝ) (ρ : Mat Z) := (c • ρ)*ρ = ρ
def Ceiling (c : ℝ) (ρ : Mat Z) :=
  ∀ u : Z → ℂ, c*(ray u*ρ).trace.re ≤ weight u
def tests (c : ℝ) (U : I → Mat Z) (i : I) := c • U i

theorem trivial (h : State ρ) : Ceiling 1 ρ := by
  intro u
  simpa only [one_mul,trace_ray,Complex.ofReal_re] using
    ProgramPacking.distinguish (ray_psd u) h

theorem square (q : Flat c ρ) : (c • ρ)*(c • ρ) = c • ρ := by
  rw [Matrix.mul_smul,show c • ρ * ρ = ρ from q]

theorem projector (p : 0 ≤ c) (h : State ρ) (q : Flat c ρ) : (1-c • ρ).PosSemidef := by
  have g := Matrix.posSemidef_conjTranspose_mul_self (1-c • ρ)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    (h.positive.smul p).isHermitian.eq,sub_mul,one_mul,mul_sub,mul_one,square q,sub_self,
    sub_zero] at g
  exact g

theorem ceiling (p : 0 ≤ c) (h : State ρ) (q : Flat c ρ) : Ceiling c ρ := by
  intro u
  have b := (ProgramPacking.trace_product (ray_psd u) (projector p h q)).1
  rwa [mul_sub,mul_one,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,trace_ray,
    Complex.real_smul,Complex.sub_re,Complex.ofReal_re,Complex.re_ofReal_mul,sub_nonneg] at b

theorem controls (q : Ceiling c ρ) (u : Z → ℂ) (v : I → Z → ℂ) (h : ρ = ∑ i, ray (v i)) :
    c * ∑ i, Complex.normSq (dot u (v i)) ≤ weight u := by
  have t := q u
  simpa only [h,mul_sum,Matrix.trace_sum,BinaryPurity.trace_product,Complex.re_sum,
    Complex.ofReal_re] using t

end ClockNetwork.DateReader
