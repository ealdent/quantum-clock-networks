import Formal.ClockProgramTrace
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
For a pure state use the normalized component in each occupied
energy subspace. Zero components do not require a choice of direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

variable (r : Reference Y) (B : Bands r.law E)

abbrev Live := {i : I // B.part i r.state ≠ 0}

def coefficient (i : Live r B) : ℂ :=
  (Real.sqrt (weight (B.part i.val r.state)) : ℂ)

def direction (i : Live r B) := Challenge.unit (B.part i.val r.state)

theorem occupied (i : Live r B) : 0 < weight (B.part i.val r.state) :=
  lt_of_le_of_ne (weight_nn _) (fun e => i.property ((weight_zero _).mp e.symm))

theorem restores (i : Live r B) :
    coefficient r B i • direction r B i = B.part i.val r.state := by
  have p : coefficient r B i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (occupied r B i)).ne'
  unfold direction Challenge.unit
  change coefficient r B i • ((coefficient r B i)⁻¹ • _) = _
  rw [smul_smul,mul_inv_cancel₀ p,one_smul]

theorem mode (i : Live r B) : Eigen r.law (E i.val) (direction r B i) := by
  rw [direction,Challenge.unit,Eigen,map_smul,B.value,smul_comm]

def family : Register.Family (Live r B) Y where
  vec := direction r B
  orth i j := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,dot_self,direction,Challenge.unit_weight _ (occupied r B i),
        Complex.ofReal_one]
    rw [if_neg h]
    have g : i.val ≠ j.val := fun e => h (Subtype.ext e)
    have t : dot (B.part i.val r.state) (B.part j.val r.state) = 0 := by
      rw [← B.herm i.val,B.split r.herm,if_neg g]
      simp [dot]
    rw [direction,direction,Challenge.unit,Challenge.unit,dot_scale_l,dot_scale_r,t]
    ring

end ClockNetwork.MixedReference
