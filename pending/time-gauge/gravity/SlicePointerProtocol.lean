import SlicePointerQubit

/-! # Time-ordered interference with two independent settings, one qubit -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Block (join join_inner)

def leftK (U V : Gate E) : Op E :=
  (1/2:ℂ) • (U.toLinearIsometry.toContinuousLinearMap + V.toLinearIsometry.toContinuousLinearMap)

def rightK (U V : Gate E) : Op E :=
  (1/2:ℂ) • (U.toLinearIsometry.toContinuousLinearMap - V.toLinearIsometry.toContinuousLinearMap)

theorem circuitK (U V : Gate E) (x : E) :
    circuit U V (join x 0) = join (leftK U V x) (rightK U V x) :=
  circuit_formula U V x

/-- The two maps of the instrument obey Kraus completeness, setting by setting. -/
theorem complete [CompleteSpace E] (U V : Gate E) :
    (leftK U V)† * leftK U V + (rightK U V)† * rightK U V = 1 := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [add_apply,one_apply,inner_add_right,mul_apply,mul_apply,adjoint_inner_right,
    adjoint_inner_right,← join_inner,← circuitK,← circuitK,
    LinearIsometryEquiv.inner_map_map,join_inner,inner_zero_left,add_zero]

variable {A B : Op E}

def first (D : Code A) (R : Gate E) (i : Bool) : Gate E := (D.gate i).trans R

def second (F : Code B) (R : Gate E) (j : Bool) : Gate E :=
  (R.trans (F.gate j)).trans (phase (-Complex.I) (by simp))

/-- The branch gates need only chronological access to A and B. -/
theorem chronological (D : Code A) (F : Code B) (R : Gate E) (i j : Bool) (x : Ports E) :
    circuit (first D R i) (second F R j) x =
      hadamard (parallel (LinearIsometryEquiv.refl ℂ E)
        ((F.gate j).trans (phase (-Complex.I) (by simp)))
        (parallel R R (parallel (D.gate i) (LinearIsometryEquiv.refl ℂ E) (hadamard x)))) := rfl

def four (f : Bool → Bool → ℝ) : ℝ :=
  (f false false + f false true + f true false + f true true) / 4

def yes (D : Code A) (F : Code B) (R : Gate E) (x : E) :=
  four fun i j => plus (first D R i) (second F R j) x

def no (D : Code A) (F : Code B) (R : Gate E) (x : E) :=
  four fun i j => minus (first D R i) (second F R j) x

def bias (D : Code A) (F : Code B) (R : Gate E) (x : E) :=
  yes D F R x - no D F R x

theorem laws (D : Code A) (F : Code B) (R : Gate E) (x : E) :
    0 ≤ yes D F R x ∧ 0 ≤ no D F R x ∧ yes D F R x + no D F R x = ‖x‖^2 := by
  refine ⟨by unfold yes four plus; positivity, by unfold no four minus; positivity, ?_⟩
  have h i j := total (first D R i) (second F R j) x
  unfold yes no four
  linarith only [h false false,h false true,h true false,h true true]

theorem bias_eq (D : Code A) (F : Code B) (R : Gate E) (x : E) :
    bias D F R x = (⟪R (A x),B (R x)⟫_ℂ).im := by
  have h (i j : Bool) : plus (first D R i) (second F R j) x -
      minus (first D R i) (second F R j) x = (⟪R (D.gate i x), F.gate j (R x)⟫_ℂ).im := by
    rw [difference]
    change (⟪R (D.gate i x), (-Complex.I) • F.gate j (R x)⟫_ℂ).re = _
    simp [inner_smul_right]
  have hp := congrArg (fun w : ℂ => w.im)
    (show ⟪R (D.gate false x) + R (D.gate true x), F.gate false (R x) + F.gate true (R x)⟫_ℂ =
          ⟪R (A x) + R (A x), B (R x) + B (R x)⟫_ℂ by
      rw [← map_add,D.pair,map_add,F.pair])
  simp only [inner_add_left,inner_add_right,Complex.add_im] at hp
  unfold bias yes no four
  linarith only [hp,h false false,h false true,h true false,h true true]

theorem bias_yes (D : Code A) (F : Code B) (R : Gate E) (x : E) :
    bias D F R x = 2 * yes D F R x - ‖x‖^2 := by
  unfold bias
  linarith only [(laws D F R x).2.2]

#print axioms complete
#print axioms chronological
#print axioms laws
#print axioms bias_eq
end ADM.Slice.Pointer
