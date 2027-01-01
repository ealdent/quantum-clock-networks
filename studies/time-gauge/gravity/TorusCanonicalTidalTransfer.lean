import TorusCanonicalTidalOperator

/-! The model transports the oscillator graph to the actual normalized solutions. -/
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
open TorusSpace (Point)
open LatticeTT (freq pol turn)
open ADM.Slice.WaveSharp (angle)
variable {A : Finset Site} {x : Space} {δ : ℝ}

theorem model_plane (s c t h : ℝ) (hi : i ∈ A) (j : Fin 2) (hx : regular x) :
    let U := model s c t A
    let columns := fun Q P => row s c t i (rotor (angleAt s c t i) * Complex.mk Q P)
    canonicalQ h i j (U x) = U (linear h i j (columns 1 0).re (columns 0 1).re x) ∧
    canonicalP h i j (U x) = U (linear h i j (columns 1 0).im (columns 0 1).im x) := by
  have hr := ((rotate_admissible (angleAt s c t)).domain x).mpr hx
  obtain ⟨hq,hp⟩ := plane_row ((meter_spec s c A t).rows i hi) h j hr
  obtain ⟨hq',hp'⟩ := rotate_plane (angleAt s c t) h i j hx
  dsimp only [model,LinearIsometryEquiv.trans_apply]
  rw [hq,hp,hq',hp',← map_smul,← map_smul,← map_sub,← map_smul]
  simp only [row_eq,rotate_pair,linear,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_neg]
  constructor
  all_goals
    apply congrArg (meter s c A t)
    apply congrArg (rotate (angleAt s c t))
    module

theorem transfer (hb : Matched s β) (hc : c ≠ 0) (t : ℝ) (hi : i ∈ A)
    (j : Fin 2) (hx : regular x) :
    let U := model s c t A
    let τ := proper s c t
    let f := Mode.unitSolution c (siteFreq i) (siteFreq_pos i) 1 0
    let g := Mode.unitSolution c (siteFreq i) (siteFreq_pos i) 0 1
    physicalX β i j (U x) = U (linear β.hbar i j (f.x τ) (g.x τ) x) ∧
    physicalP β i j (U x) = U (linear β.hbar i j (f.p τ) (g.p τ) x) := by
  have h := model_plane s c t β.hbar hi j hx
  dsimp only [angleAt] at h
  rw [← unit_row hb hc t i 1 0,← unit_row hb hc t i 0 1] at h
  dsimp only [physicalX,physicalP]
  rw [h.1,h.2,← Complex.coe_smul,← Complex.coe_smul,← map_smul,← map_smul]
  have hp := β.pos i
  have hw := Complex.ofReal_ne_zero.mpr hp.ne'
  simp only [linear,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv,
    smul_add,smul_smul,inv_mul_cancel_left₀ hw, mul_div_cancel₀ _ hw,and_self]

#print axioms model_plane
#print axioms transfer
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
