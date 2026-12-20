import Formal.ClockFullPeriodResult

/-!
A projective alignment has a common vector phase on every chain of nonorthogonal states. Work directly with two possible aligning unitaries.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayBasis
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {s t r : Finset Y} {i j : Y}

theorem apply_ray (x y : X → ℂ) : ray x *ᵥ y = dot x y • x := by
  rw [ray,Matrix.vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

theorem lift (h : dot x x = 1) (k : dot y y = 1) (p : ray x = ray y) :
    ∃ a : ℂ, Complex.normSq a = 1 ∧ x = a • y := by
  have e : x = dot y x • y := by
    rw [← apply_ray,← p,apply_ray,h,one_smul]
  refine ⟨_,?_,e⟩
  have t : dot (dot y x • y) (dot y x • y) = 1 := by rw [← e,h]
  rw [dot_scale_l,dot_scale_r,k,mul_one,← Complex.normSq_eq_conj_mul_self] at t
  exact_mod_cast t

def Agree (f : Y → X → ℂ) (s : Finset Y) (U V : Mat X) :=
  ∀ i ∈ s, changeBasis U (ray (f i)) = changeBasis V (ray (f i))

def Together (f : Y → X → ℂ) (s : Finset Y) :=
  ∀ U V : Mat X, BasisChange U → BasisChange V → Agree f s U V →
    ∃ a : ℂ, Complex.normSq a = 1 ∧ ∀ i ∈ s, U *ᵥ f i = a • (V *ᵥ f i)

theorem single_phase (h : Normal f) (u : BasisChange U) (v : BasisChange V)
    (e : changeBasis U (ray (f i)) = changeBasis V (ray (f i))) :
    ∃ a : ℂ, Complex.normSq a = 1 ∧ U *ᵥ f i = a • (V *ᵥ f i) := by
  rw [send,send] at e
  exact lift ((preserve u _ _).trans (h i)) ((preserve v _ _).trans (h i)) e

theorem equalize (u : BasisChange U) (v : BasisChange V)
    (p : U *ᵥ x = a • (V *ᵥ x)) (q : U *ᵥ y = b • (V *ᵥ y))
    (w : Complex.normSq a = 1) (e : dot x y ≠ 0) : b = a := by
  have k := preserve u x y
  rw [p,q,dot_scale_l,dot_scale_r,preserve v,← mul_assoc] at k
  have r : conj a * b = 1 := mul_right_cancel₀ e (by rw [k,one_mul])
  rw [← one_mul b,← Complex.ofReal_one,← w,Complex.normSq_eq_conj_mul_self,
    mul_comm (conj a),mul_assoc,r,mul_one]

end ClockNetwork.RayBasis
