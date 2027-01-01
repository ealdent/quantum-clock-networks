import TorusCanonicalTidalField
import TorusCanonicalTidalPacket

/-! Exact charged creation and annihilation coefficients for the two standing
quadratures of one gravitational Fourier site. -/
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

open Smear (Profile)
open Fock (waveLabel)

/-- Two signed frequencies, retaining the Hermitian sum. -/
def signedField (i : Site) (L : Bool → ℂ) (x : Space) : Space :=
  ∑ b : Bool, (L b • fullCreate (.inr (i,b)) x +
    conj (L b) • fullAnnihilate (.inr (i,b)) x)

theorem signedField_scale (i : Site) (r : ℝ) (L : Bool → ℂ) (x : Space) :
    signedField i (fun b => (r:ℂ) * L b) x = (r:ℂ) • signedField i L x := by
  simp only [signedField,map_mul,Complex.conj_ofReal,mul_smul,Finset.smul_sum,smul_add]

theorem signedField_eq (h : ℝ) (i : Site) (F : Mode.Quadratures) (x : Space) :
    (∑ j : Fin 2, standingField h i j F x) = signedField i (chartCreation h F) x := by
  simp only [standingField,linear,canonicalQ,canonicalP,lower,raise,Fin.sum_univ_two,
    signedField,Fintype.sum_bool,chartCreation,Mode.standingCreation,
    map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,starRingEnd_self_apply]
  module

theorem area_label (p : Profile δ) (i : Site) (b : Bool) :
    area p (waveLabel (i,b)).1 = area p i.1.val := by
  cases b
  · exact area_neg p _
  · rfl

/-- Contribution of the two standing modes of one site to the smeared
orthonormal-frame Weyl operator. -/
def localField (p : Profile δ) (β : ScaleTT.Frame) (c τ : ℝ) (i : Site)
    (y : Point) (u : Slot) (x : Space) : Space :=
  (Complex.ofReal ((size c τ ^ 2)⁻¹) * (area p i.1.val : ℂ)) •
    ∑ j : Fin 2, field β c τ i j y u x

theorem local_transfer (p : Profile δ) (hb : Matched s β) (hc : c ≠ 0) (t : ℝ)
    (hi : i ∈ A) (y : Point) (u : Slot) (hx : regular x) :
    let U := model s c t A
    let τ := proper s c t
    localField p β c τ i y u (U x) =
      U (signedField i (tetrad p c β.hbar u τ y i) x) := by
  dsimp only [localField]
  simp only [field_transfer hb hc t hi _ y u hx,← map_sum,← map_smul,signedField_eq]
  apply congrArg (model s c t A)
  have he : tetrad p c β.hbar u (proper s c t) y i =
      (fun b => (((size c (proper s c t) ^ 2)⁻¹ * area p i.1.val : ℝ):ℂ) *
        chartCreation β.hbar (Mode.read c (TensorForm.forward_ne i.1.property)
          i.2 u (proper s c t) y) b) := by
    funext b
    rw [tetrad,area_label,Complex.ofReal_mul,mul_assoc]
  rw [he,signedField_scale,Complex.ofReal_mul]

#print axioms signedField_eq
#print axioms local_transfer
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
