import NormalWaveMomentum
import NormalLocalPair

/-! # A single extra integrated squared-volume reading and scalar positions suffice -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
open Algebraic
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

theorem slide_local (f : R) : Within f (slide f) := by
  intro s hs z
  rw [slide_X]
  funext j
  rw [Contact.fieldMult_apply,Pi.zero_apply]
  cases j with
  | none => exact hs
  | some p => exact mul_zero _

/-- The scalar translation momentum is a derived observable here. -/
theorem scalar_no_form (F : Pairing) (u : Interaction) (r : ℝ)
    (h : Paired F (H u r 1)) (v : Paired F (mult squareDensity))
    (m : ∀ f, Paired F (mult (fieldTest f))) : F = 0 := by
  apply local_no_form F (N := 1) one_ne_zero
  intro f hf
  rw [one_mul,pow_two] at hf
  have a : Paired F (momentum (H u r 1) mult f) :=
    (((h.move v).move h).scale (2/3:ℂ) (by simp only [map_div₀,map_ofNat])).move (m f)
  exact ⟨_,_,a,fun _ hp => by rw [wave_momentum,hp _ (slide_local f)],
    _,Complex.ofReal_ne_zero.mpr hf.ne',(wave_kinematics u r).canonical f f⟩

theorem scalar_null {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {j : Wave →ₗ[ℂ] E} (u : Interaction) (r : ℝ)
    (h : Sym j (H u r 1)) (v : Sym j (mult squareDensity))
    (m : ∀ f, Sym j (mult (fieldTest f))) : j = 0 :=
  pull_zero (scalar_no_form (pull j) u r h v m)
#print axioms slide_local
#print axioms scalar_no_form
#print axioms scalar_null
end ADM.Quantum.NormalField
