import TorusCanonicalTidalGraph

/-! In the direction used by `install`, the inverse triangular matrix
recovers the free canonical plane from the physical x and P. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}
open AntiWick.Infinite (Space neutral)
variable {A : Finset Site} {x : Space}

/-- The projection to the neutral sector in `install` uses the same
meter as the full-space formulas below. -/
theorem install_direction (s c t : ℝ) {P : instruments} (hP : Supported A P.val)
    (y : ↥neutral) :
    ((install s c t P).val y).val =
      meter s c A t (P.val ((dial s c A t).symm y)).val := by
  rw [install_apply s c t hP]
  rfl

theorem installed_plane (s c t h : ℝ) (hi : i ∈ A) (j : Fin 2) (hx : regular x) :
    let U := meter s c A t
    U (canonicalQ h i j (U.symm x)) =
      (exp t : ℂ) • canonicalQ h i j x + ((1 / gain s c i : ℝ) : ℂ) • canonicalP h i j x ∧
    U (canonicalP h i j (U.symm x)) = (exp (-t) : ℂ) • canonicalP h i j x := by
  have hU := meter_spec s c A t
  obtain ⟨hQ,hP⟩ := plane_row (send_inv (hU.rows i hi) hU.good) h j hx
  dsimp only
  rw [hQ,hP,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,
    neg_neg,Complex.ofReal_neg,neg_smul,sub_neg_eq_add]
  exact ⟨rfl,rfl⟩

def physicalX (β : ScaleTT.Frame) (i : Site) (j : Fin 2) (x : Space) : Space :=
  ((β.width i)⁻¹ : ℝ) • canonicalQ β.hbar i j x

def physicalP (β : ScaleTT.Frame) (i : Site) (j : Fin 2) (x : Space) : Space :=
  β.width i • canonicalP β.hbar i j x

private theorem coeffs (hb : Matched s β) (hc : c ≠ 0) (t : ℝ) (i : Site) :
    let ω := siteFreq i
    let a := size c (proper s c t)
    let b := β.width i
    Real.sqrt (ω/2) * (a * b⁻¹) = exp t ∧
    Real.sqrt (ω/2) * (2 * hubble c / ω^2 * b) = 1 / gain s c i ∧
    Real.sqrt (2/ω) / a * b = exp (-t) := by
  have hw := siteFreq_pos i
  dsimp only
  rw [hb i,Pair.width,size_eq _ _ hc,Real.exp_add,inverse_gain _ hc,Real.exp_neg]
  refine ⟨by field_simp,?_,?_⟩
  · field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  · field_simp
    nlinarith [sqrt_cancel hw]

/-- Recovery of √(ω/2)·(C,D) by conjugation on the common graph.
This does not extend a charged linear field to a neutral endomorphism. -/
theorem geometric_plane (hb : Matched s β) (hc : c ≠ 0) (t : ℝ) (hi : i ∈ A)
    (j : Fin 2) (hx : regular x) :
    let U := meter s c A t
    let ω := siteFreq i
    let a := size c (proper s c t)
    U (canonicalQ β.hbar i j (U.symm x)) =
      Real.sqrt (ω/2) • (a • physicalX β i j x + (2 * hubble c / ω^2) • physicalP β i j x) ∧
    U (canonicalP β.hbar i j (U.symm x)) = (Real.sqrt (2/ω) / a) • physicalP β i j x := by
  obtain ⟨h₁,h₂,h₃⟩ := coeffs hb hc t i
  obtain ⟨hQ,hP⟩ := installed_plane s c t β.hbar hi j hx
  dsimp only [physicalX,physicalP]
  rw [hQ,hP,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,smul_smul]
  simp only [Complex.coe_smul,mul_assoc,h₁,h₂,h₃,and_self]

#print axioms install_direction
#print axioms installed_plane
#print axioms geometric_plane
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
