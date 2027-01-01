import GowdyVolumeSplitMinSlices
import GowdyVolumeSubtractGround

/-! # Minimum of an extensive tensor sum

Arbitrary vectors satisfy the sum of the two lower bounds. A product
of ground vectors is an exact unit eigenvector at this value. -/
noncomputable section
namespace ADM.Gowdy.VolumeSplitMin
open VolumeRotor VolumeJoin VolumeProp
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
open VolumeSubtract (ground ground_vector ground_lower)

variable {N M m : ℕ} [NeZero N] [NeZero M] [NeZero m]
  (e : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M))
local notation "L" => splitConfig (m := m) e
local notation "R" => Equiv.trans (splitConfig (m := m) e) (Equiv.prodComm _ _)

theorem split_form {A : SiteOp (N+M) m} {B : SiteOp N m} {D : SiteOp M m} {r s : ℝ}
    (ha : ∀ x y, A (tensor e x y) = tensor e (B x) y + tensor e x (D y))
    (hb : ∀ x, r * ‖x‖^2 ≤ (⟪x,B x⟫_ℂ).re) (hd : ∀ y, s * ‖y‖^2 ≤ (⟪y,D y⟫_ℂ).re)
    (z : Space (N+M) m) :
    (r + s) * ‖z‖^2 ≤ (⟪z,A z⟫_ℂ).re := by
  rw [inner_split e ha,Complex.add_re,Complex.re_sum,Complex.re_sum,add_mul]
  apply add_le_add
  · rw [norm_slices L z,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hb (slice L j z)
  · rw [norm_slices R z,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hd (slice R i z)

section Normalization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (B : Model E) (n : ℕ) (b : ℝ)

private theorem divided (x : E) :
    ground B b / (n:ℝ) * ‖x‖^2 ≤ (⟪x,((n:ℝ)⁻¹ • B.C b) x⟫_ℂ).re := by
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ground_lower B b x) (by positivity)

private theorem eigenvector [FiniteDimensional ℂ E] [Nontrivial E] :
    ∃ x : E, ‖x‖ = 1 ∧ ((n:ℝ)⁻¹ • B.C b) x = ((ground B b / (n:ℝ) : ℝ) : ℂ) • x := by
  obtain ⟨x,hx,he⟩ := ground_vector B b
  refine ⟨x,hx,?_⟩
  rw [ContinuousLinearMap.smul_apply,he,← Complex.coe_smul,smul_smul,
    div_eq_inv_mul,Complex.ofReal_mul]

end Normalization

variable (A : SiteOp (N+M) m) (B : Model (Space N m)) (D : Model (Space M m)) (b : ℝ)
local notation "S" => ground B b / (N:ℝ) + ground D b / (M:ℝ)

theorem model_lower (ha : ∀ x y, A (tensor e x y) =
      tensor e (((N:ℝ)⁻¹ • B.C b) x) y + tensor e x (((M:ℝ)⁻¹ • D.C b) y))
    (z : Space (N+M) m) (hz : ‖z‖ = 1) :
    S ≤ (⟪z,A z⟫_ℂ).re := by
  simpa only [hz,one_pow,mul_one] using
    (split_form e ha (divided B N b) (divided D M b) z)

theorem model_product (ha : ∀ x y, A (tensor e x y) =
      tensor e (((N:ℝ)⁻¹ • B.C b) x) y + tensor e x (((M:ℝ)⁻¹ • D.C b) y)) :
    ∃ (x : Space N m) (y : Space M m), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      A (tensor e x y) = ((S : ℝ) : ℂ) • tensor e x y := by
  obtain ⟨x,hx,ex⟩ := eigenvector B N b
  obtain ⟨y,hy,ey⟩ := eigenvector D M b
  refine ⟨x,y,hx,hy,?_⟩
  rw [ha,ex,ey,map_smul,map_smul,ContinuousLinearMap.smul_apply,Complex.ofReal_add,add_smul]

theorem model_attain (ha : ∀ x y, A (tensor e x y) =
      tensor e (((N:ℝ)⁻¹ • B.C b) x) y + tensor e x (((M:ℝ)⁻¹ • D.C b) y)) :
    ∃ z : Space (N+M) m, ‖z‖ = 1 ∧ (⟪z,A z⟫_ℂ).re = S := by
  obtain ⟨x,y,hx,hy,he⟩ := model_product e A B D b ha
  have hz : ‖tensor e x y‖ = 1 := by rw [tensor_norm,hx,hy,mul_one]
  refine ⟨tensor e x y,hz,?_⟩
  rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hz]
  simp

#print axioms split_form
#print axioms model_lower
#print axioms model_product
#print axioms model_attain
end ADM.Gowdy.VolumeSplitMin
