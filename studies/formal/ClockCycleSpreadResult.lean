import Formal.ClockCycleSpreadDiagonalize

/-!
The full spectral upper bound holds for arbitrary positive matrices of the same dimension. Clock shifts preserve the profile, so the order bound depends on a sum of cubes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleSpread
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k l : ℕ} {d n : ℕ}
variable {α β γ : ℕ → ℝ} {P Q R : ℕ → Mat Z}
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
variable {U : Mat Z} {e : Z ≃ Fin d}

theorem carries (p : Proj A) (q : BasisChange U) : Proj (changeBasis U A) := by
  refine ⟨((positive p).mul_mul_conjTranspose_same U).isHermitian,?_⟩
  have t (D : Mat Z) : U.conjTranspose * (U * D) = D := by
    rw [← mul_assoc,show U.conjTranspose * U = 1 from q,one_mul]
  simp only [changeBasis,mul_assoc,t]
  rw [← mul_assoc A,p.2]

theorem resolve (p : Profile A α) : ∃ P, Layers A α P := by
  obtain ⟨d,e,U,a,b,rfl⟩ := p
  have g := cardinal e
  subst d
  refine ⟨fun i => changeBasis U (prefixAt e i),a,fun i _ => carries (prefix_proj e i) b,?_,?_⟩
  · intro i h
    rw [changeBasis,Matrix.trace_mul_cycle,show U.conjTranspose * U = 1 from b,one_mul,
      prefix_count e h]
  rw [prefix_sum a e]
  simp only [changeBasis,mul_sum,sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem bound (p : Profile A α) (q : Profile B β) (r : Profile C γ) :
    4 * |imag A B C| ≤ spreadProduct (Fintype.card Z) α β γ := by
  obtain ⟨_,f⟩ := resolve p
  obtain ⟨_,g⟩ := resolve q
  obtain ⟨_,h⟩ := resolve r
  exact layers f g h

theorem universal (p : A.PosSemidef) (q : B.PosSemidef) (r : C.PosSemidef) :
    4 * |imag A B C| ≤ spreadProduct (Fintype.card Z) (sorted p) (sorted q) (sorted r) :=
  bound (profile p) (profile q) (profile r)

theorem shifted (p : Profile A α) (F : Z → ℝ) (s : ℝ) :
    Profile (ExchangeRead.shifted F A s) α := by
  rw [← FrameOrder.moved]
  exact rotated p (FrameOrder.unit F s)

theorem clock (p : Profile A α) (F : Z → ℝ) (s : ℝ) :
    4 * |(FrameOrder.mark F A s).im| ≤ cube (Fintype.card Z) α := by
  rw [← identical]
  exact bound p (shifted p F s) (shifted p F (2*s))

theorem ceiling (h : State A) (F : Z → ℝ) (s : ℝ) :
    FrameOrder.success F A s ≤ 1/2 + cube (Fintype.card Z) (sorted h.positive) /
      (4 * Real.sqrt 3) := by
  rw [FrameOrder.success]
  apply add_le_add le_rfl
  have t := clock (profile h.positive) F s
  have p : 0 < Real.sqrt 3 := by positivity
  field_simp
  linarith

end ClockNetwork.CycleSpread
