import TorusSharpHusimiCross

/-! # Exact joint error of the physically calibrated shear readout -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral law momentum analyze)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

/-- The coherent center of a classical marked shear and conjugate momentum. -/
def husimiCenter (ρ : TorusQuantum.Width) (q p : ℝ) : ℂ :=
  ⟨ρ.val * q / Real.sqrt 2,p / (Real.sqrt 2 * ρ.val)⟩

variable {ρ : TorusQuantum.Width} {h : ℝ} {i : Fin 5} {x yq yp : ↥neutral}

namespace Husimi

private theorem scaled_creator (ρ : TorusQuantum.Width) (hh : 0 < h)
    (q p : ↥neutral) :
    (Real.sqrt h : ℂ) • creator h q p =
      minus ρ ((positionScale ρ h:ℂ) • q) ((((positionScale ρ h)⁻¹:ℝ) : ℂ) • p) := by
  have hr := ρ.property
  have hs := Real.sqrt_pos.mpr hh
  have he : Real.sqrt h = a ρ * positionScale ρ h := by
    unfold a positionScale
    field_simp
  have hp : Real.sqrt h / 2 / h = b ρ * (positionScale ρ h)⁻¹ := by
    unfold b positionScale
    field_simp
    nlinarith [Real.sq_sqrt hh.le,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hc : (-Complex.I * (h:ℂ))⁻¹ = Complex.I/(h:ℂ) := by
    rw [mul_inv,inv_neg,Complex.inv_I,neg_neg,div_eq_mul_inv]
  rw [creator,smul_sub,minus,smul_smul,smul_smul,smul_smul,smul_smul,hc]
  congr 1
  · rw [← Complex.ofReal_mul,← he]
  · rw [mul_assoc Complex.I,← Complex.ofReal_mul,← hp]
    push_cast
    ring_nf

theorem center_eq (ρ : TorusQuantum.Width) (q p : ℝ) :
    conj (husimiCenter ρ q p) =
      (a ρ:ℂ) * (q:ℂ) - Complex.I * (b ρ:ℂ) * (p:ℂ) := by
  apply Complex.ext <;> simp [husimiCenter] <;> simp only [a,b] <;> ring

theorem centered (ρ : TorusQuantum.Width) (hh : 0 < h)
    (hq : Scaled (Q i) (positionScale ρ h) x yq)
    (hp : Scaled (P h i) (positionScale ρ h)⁻¹ x yp) (q p : ℝ) :
    Integrable (husimiError i h (husimiCenter ρ q p) x) (law AllMode) ∧
    (∫ z, husimiError i h (husimiCenter ρ q p) x z ∂law AllMode) =
      ‖minus ρ (yq - (q:ℂ) • x) (yp - (p:ℂ) • x)‖^2 := by
  have hd := (scale_pos ρ hh).ne'
  obtain ⟨u,hu,rfl⟩ := (scaled_iff hd).mp hq
  obtain ⟨v,hv,rfl⟩ := (scaled_iff (inv_ne_zero hd)).mp hp
  obtain ⟨hi,he⟩ := integrated hh.ne' hu hv (husimiCenter ρ q p)
  refine ⟨hi,he.trans ?_⟩
  rw [scaled_creator ρ hh,center_eq]
  congr 2
  unfold minus
  module

end Husimi

theorem husimi_exact (hh : 0 < h) (hx : ‖x‖ = 1)
    (hq : Scaled (Q i) (positionScale ρ h) x yq)
    (hp : Scaled (P h i) (positionScale ρ h)⁻¹ x yp) (q p : ℝ) :
    Integrable (husimiError i h (husimiCenter ρ q p) x) (law AllMode) ∧
    (∫ z, husimiError i h (husimiCenter ρ q p) x z ∂law AllMode) =
      ρ.val^2/2 * ‖yq - (q:ℂ) • x‖^2 + 1/(2*ρ.val^2) * ‖yp - (p:ℂ) • x‖^2 + h/2 := by
  obtain ⟨hi,he⟩ := Husimi.centered ρ hh hq hp q p
  rw [Husimi.minus_sq,Husimi.centered_im hh.ne' (scale_pos ρ hh).ne' hq hp,hx,one_pow,
    mul_one] at he
  exact ⟨hi,he⟩

/-- The full joint noise floor is h, with equality precisely when the centered
    annihilation vector vanishes. No spectator-mode regularity is required. -/
theorem husimi_floor (hh : 0 < h) (hx : ‖x‖ = 1)
    (hq : Scaled (Q i) (positionScale ρ h) x yq)
    (hp : Scaled (P h i) (positionScale ρ h)⁻¹ x yp) (q p : ℝ) :
    h ≤ (∫ z, husimiError i h (husimiCenter ρ q p) x z ∂law AllMode) ∧
    ((∫ z, husimiError i h (husimiCenter ρ q p) x z ∂law AllMode) = h ↔
      Husimi.plus ρ (yq - (q:ℂ) • x) (yp - (p:ℂ) • x) = 0) := by
  rw [(Husimi.centered ρ hh hq hp q p).2,Husimi.gap,
    Husimi.centered_im hh.ne' (scale_pos ρ hh).ne' hq hp,hx,one_pow,mul_one,show 2 * (h / 2) = h by ring]
  exact ⟨le_add_of_nonneg_left (sq_nonneg _),by simp⟩

#print axioms Husimi.centered
#print axioms husimi_exact
#print axioms husimi_floor

end ADM.Quantum.Sharp.Free
