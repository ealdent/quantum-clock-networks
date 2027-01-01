import GowdyVolumeUVAffineSquare

/-! # The transformed Hamiltonian on the balanced diagonal

This gives the formal coefficient equation, including the endpoint
at occupation zero. It makes no Hilbert-domain assertion.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Mode
open scoped ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def smoothH (w b : ℝ) : Op :=
  ((w:ℂ)*(Real.exp b:ℂ)/2) • (Np+Nm) + ((shearRate w b:ℂ)/4) • square

theorem smoothH_charge (w b : ℝ) : smoothH w b * charge = charge * smoothH w b := by
  have hn : (Np+Nm) * charge = charge * (Np+Nm) := by
    apply LinearMap.ext
    intro x
    funext ⟨i,j⟩
    simp only [Module.End.mul_apply,LinearMap.add_apply,Pi.add_apply,Np_apply,Nm_apply,charge_apply]
    ring
  rw [smoothH,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    square_charge,hn]

theorem smoothH_balanced (w b : ℝ) {x : Series} (hx : Balanced x) : Balanced (smoothH w b x) := by
  rw [← charge_zero_iff,← Module.End.mul_apply,← smoothH_charge,Module.End.mul_apply,
    (charge_zero_iff _).mpr hx,map_zero]

theorem smooth_generator_row (w b : ℝ) (x : ℕ → ℂ) (j : ℕ) :
    ((-Complex.I) • smoothH w b) (diagonal x) (j,j) =
      -Complex.I * (((w:ℂ)*(Real.exp b:ℂ)+(shearRate w b:ℂ)/2)*(j:ℂ)*x j +
        (shearRate w b:ℂ)/4*((j:ℂ)*x (j-1)+((j:ℂ)+1)*x (j+1))) := by
  simp only [smoothH,LinearMap.smul_apply,LinearMap.add_apply,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,Np_apply,Nm_apply,square_row,diagonal_apply]
  ring

theorem smooth_generator_diagonal (w b : ℝ) (x : ℕ → ℂ) :
    ((-Complex.I) • smoothH w b) (diagonal x) =
      diagonal (fun j =>
        -Complex.I * (((w:ℂ)*(Real.exp b:ℂ)+(shearRate w b:ℂ)/2)*(j:ℂ)*x j +
        (shearRate w b:ℂ)/4*((j:ℂ)*x (j-1)+((j:ℂ)+1)*x (j+1)))) := by
  funext ⟨i,j⟩
  by_cases he : i = j
  · subst j
    rw [diagonal_apply,smooth_generator_row]
  · rw [LinearMap.smul_apply,Pi.smul_apply,
      smoothH_balanced w b (diagonal_balanced x) i j he,smul_zero,diagonal_balanced _ i j he]

theorem smooth_diagonal_evolves (w b : ℝ) {x : ℝ → ℕ → ℂ}
    (hx : ∀ j : ℕ, HasDerivAt (fun t => x t j)
      (-Complex.I * (((w:ℂ)*(Real.exp b:ℂ)+(shearRate w b:ℂ)/2)*(j:ℂ)*x b j +
        (shearRate w b:ℂ)/4*((j:ℂ)*x b (j-1)+((j:ℂ)+1)*x b (j+1)))) b) (p : ℕ × ℕ) :
    HasDerivAt (fun t => diagonal (x t) p)
      (((-Complex.I) • smoothH w b) (diagonal (x b)) p) b := by
  rw [smooth_generator_diagonal]
  rcases p with ⟨i,j⟩
  by_cases he : i = j
  · subst j
    simp only [diagonal_apply]
    exact hx i
  · simp only [diagonal_balanced _ i j he]
    exact hasDerivAt_const _ _

#print axioms smoothH
#print axioms smoothH_charge
#print axioms smoothH_balanced
#print axioms smooth_generator_row
#print axioms smooth_generator_diagonal
#print axioms smooth_diagonal_evolves

end ADM.Gowdy.VolumeUV.Mode
