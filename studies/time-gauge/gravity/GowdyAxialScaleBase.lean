import GowdyGeometry

/-! # Constant changes of the overall metric factor in the polarized chart

The Riemann tensor uses one raised index. The derivative formulas concern
the supplied coordinate fields on the same cover and the same time domain.
-/
noncomputable section
namespace ADM.Gowdy.AxialScale
open Finset
open scoped ContDiff ENat
set_option maxHeartbeats 750000

variable {L : ℝ} {φ γ : Field}

theorem partialD_smul (L : ℝ) (f : Field) (i : Four) (p : ℝ × ℝ) :
    partialD i (L • f) p = L * partialD i f p := by
  fin_cases i
  · exact deriv_const_mul_field (v := fun t => f (t,p.2)) L
  · exact deriv_const_mul_field (v := fun x => f (p.1,x)) L
  · exact (mul_zero L).symm
  · exact (mul_zero L).symm

theorem levi_smul (hL : L ≠ 0) (g b : Tensor4) :
    levi (L • g) (L⁻¹ • b) = levi g b := by
  funext i j k p
  unfold levi
  refine sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, partialD_smul, smul_eq_mul]
  field_simp

theorem gradient_smul (hL : L ≠ 0) (b : Tensor4) (f : Field) (p : ℝ × ℝ) :
    gradientNorm (L⁻¹ • b) (L • f) p = L * gradientNorm b f p := by
  simp only [gradientNorm, mul_sum, Pi.smul_apply, partialD_smul, smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  field_simp

def metric (L : ℝ) (φ γ : Field) : Tensor4 := L • Gowdy.metric φ γ

def inverse (L : ℝ) (φ γ : Field) : Tensor4 := L⁻¹ • Gowdy.inverse φ γ

theorem metric_apply (L : ℝ) (φ γ : Field) (i j : Four) (p : ℝ × ℝ) :
    metric L φ γ i j p = L * Gowdy.metric φ γ i j p := rfl

theorem inverse_apply (L : ℝ) (φ γ : Field) (i j : Four) (p : ℝ × ℝ) :
    inverse L φ γ i j p = L⁻¹ * Gowdy.inverse φ γ i j p := rfl

theorem diagonal_metric (L : ℝ) (φ γ : Field) (i j : Four) (h : i ≠ j) :
    metric L φ γ i j = 0 := by
  funext p
  simp [metric_apply, Gowdy.metric, diagonal, h]

theorem signature (hL : 0 < L) (φ γ : Field) (p : ℝ × ℝ) (hp : 0 < p.1) :
    metric L φ γ 0 0 p < 0 ∧ 0 < metric L φ γ 1 1 p ∧
      0 < metric L φ γ 2 2 p ∧ 0 < metric L φ γ 3 3 p := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := Gowdy.signature φ γ p hp
  exact ⟨mul_neg_of_pos_of_neg hL h₀, mul_pos hL h₁, mul_pos hL h₂, mul_pos hL h₃⟩

theorem inverse_identity (hL : 0 < L) (φ γ : Field) (p : ℝ × ℝ) (hp : 0 < p.1)
    (i j : Four) :
    (∑ l, inverse L φ γ i l p * metric L φ γ l j p) = if i = j then (1:ℝ) else 0 := by
  rw [← Gowdy.inverse_identity φ γ p hp i j]
  refine sum_congr rfl fun l _ => ?_
  rw [inverse_apply, metric_apply, mul_mul_mul_comm, inv_mul_cancel₀ hL.ne', one_mul]

theorem toroidal (L : ℝ) (h : Toroidal φ γ) : ∀ i j, Periodic (metric L φ γ i j) := by
  intro i j t ht x
  rw [metric_apply, metric_apply, h i j t ht]

theorem connection_eq (hL : 0 < L) (φ γ : Field) :
    levi (metric L φ γ) (inverse L φ γ) = connection φ γ :=
  levi_smul hL.ne' _ _

theorem ricci_eq (hL : 0 < L) (φ γ : Field) :
    ricci (levi (metric L φ γ) (inverse L φ γ)) = Ric φ γ :=
  congrArg ricci (connection_eq hL φ γ)

theorem riemann_eq (hL : 0 < L) (φ γ : Field) :
    riemann (levi (metric L φ γ) (inverse L φ γ)) = Riem φ γ :=
  congrArg riemann (connection_eq hL φ γ)

theorem vacuum (hL : 0 < L) (h : Vacuum φ γ) :
    ∀ p : ℝ × ℝ, 0 < p.1 → ∀ i j, ricci (levi (metric L φ γ) (inverse L φ γ)) i j p = 0 := by
  rw [ricci_eq hL]
  exact h

theorem curvedSlices (hL : 0 < L) (h : CurvedSlices φ γ) :
    ∀ t : ℝ, 0 < t → ∃ x : ℝ,
      riemann (levi (metric L φ γ) (inverse L φ γ)) 2 3 2 3 (t,x) ≠ 0 ∨
      riemann (levi (metric L φ γ) (inverse L φ γ)) 3 1 3 1 (t,x) ≠ 0 := by
  rw [riemann_eq hL]
  exact h

#print axioms partialD_smul
#print axioms levi_smul
#print axioms gradient_smul
#print axioms metric
#print axioms inverse
#print axioms metric_apply
#print axioms inverse_apply
#print axioms diagonal_metric
#print axioms signature
#print axioms inverse_identity
#print axioms toroidal
#print axioms connection_eq
#print axioms ricci_eq
#print axioms riemann_eq
#print axioms vacuum
#print axioms curvedSlices

end ADM.Gowdy.AxialScale
