import SliceSelectorOptimal

/-! # The nonzero auxiliary corner in the selector model -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000
attribute [local instance] probability
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap
variable {δ : ℝ}

variable (E) in
/-- Orthogonal removal of the translation-fixed copy. -/
def away : Op (H E) := 1 - (J E).toContinuousLinearMap ∘L ((J E).toContinuousLinearMap†)

/-- A copy of the physical space in the complementary subspace, with
normalization squared equal to price minus one. -/
def Z (δ : ℝ) (x : X) (v : E) : H E := A δ x 1 (J E v) - J E v

theorem leak (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (G : Op E) (v : E) :
    away E (A δ x G (J E v)) = Z δ x (G v) := by
  have he : ((J E).toContinuousLinearMap†) (A δ x G (J E v)) = G v :=
    congrArg (fun B : Op E => B v) (A_compress hd hu x G)
  rw [away,sub_apply,one_apply,comp_apply,he,Z]
  apply congrArg (· - J E (G v))
  apply Lp.ext
  filter_upwards [A_ae δ x G (J E v),A_ae δ x 1 (J E (G v)),J_ae v,J_ae (G v)]
    with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,one_apply]

theorem Z_orthogonal (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (v : E) :
    ((J E).toContinuousLinearMap†) (Z δ x v) = 0 := by
  have hi := (J E).toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp (J E).norm_map
  rw [Z,map_sub,← compress_apply,A_compress hd hu,one_apply,
    show ((J E).toContinuousLinearMap†) (J E v) = v from DFunLike.congr_fun hi v,sub_self]

theorem Z_norm_sq (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (v : E) :
    ‖Z δ x v‖^2 = (price δ - 1) * ‖v‖^2 := excess hd hu x 1 v

theorem Z_injective (hd : 0 < δ) (hu : δ ≤ 1) (x : X) :
    Function.Injective (Z (E:=E) δ x) := by
  intro v w he
  have hz : Z δ x (v-w) = 0 := by
    unfold Z at *
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr (by rw [sub_eq_sub_iff_sub_eq_sub]; exact he)
  have hp : 0 < price δ - 1 := sub_pos.mpr (one_lt_pow₀
    ((one_lt_div hd).mpr (by linarith only [hu,Real.two_le_pi])) (by decide))
  have hh := Z_norm_sq hd hu x (v-w)
  rw [hz,norm_zero,zero_pow (by decide)] at hh
  by_contra h
  have := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  exact (show 0 < (price δ-1)*‖v-w‖^2 by positivity).ne hh

/-- The lower corner acts on the auxiliary copy at that site as
(price − 1)G, in contrast to a dilation with a zero corner. -/
theorem same_corner (hd : 0 < δ) (hu : δ ≤ 1) (x : X) (G : Op E) (v : E) :
    away E (A δ x G (Z δ x v)) = ((price δ:ℂ)-1) • Z δ x (G v) := by
  rw [Z,map_sub,← mul_apply,A_mul,mul_one,smul_apply,map_sub,map_smul,
    leak hd hu,sub_smul,one_smul]

/-- For separated sites, this lower corner supplies precisely the
negative of the action on the embedded input. -/
theorem separated_corner (hd : 0 < δ) (hu : δ ≤ 1) {x y : X}
    (hs : δ < chord x y) (G : Op E) (v : E) :
    away E (A δ x G (Z δ y v)) = -Z δ x (G v) := by
  rw [Z,map_sub,← mul_apply,disjoint hs,zero_apply,zero_sub,map_neg,leak hd hu]

/-- The width may track any positive separation, including a time gap.
Clamping at one is harmless since the half-chord never exceeds one. -/
theorem every_pair (hd : 0 < δ) (G : ℝ → Op E) (r t : ℝ) (x y : X) :
    let d := min δ 1
    compress (J E) (A d x (G r)) = G r ∧
    compress (J E) (A d y (G t)) = G t ∧
    (δ < chord x y → A d x (G r) * A d y (G t) = 0) := by
  intro d
  have h : 0 < d := lt_min hd zero_lt_one
  exact ⟨A_compress h (min_le_right _ _) _ _,A_compress h (min_le_right _ _) _ _,
    fun hs => disjoint (lt_of_le_of_lt (min_le_left _ _) hs) _ _⟩

#print axioms every_pair
#print axioms Z_orthogonal
#print axioms Z_injective
#print axioms same_corner
#print axioms separated_corner
end ADM.Slice.Selector
