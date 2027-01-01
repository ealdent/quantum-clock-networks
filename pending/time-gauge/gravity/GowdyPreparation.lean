import GowdyEndpoints
import GowdyPhysicalRestricted

/-! # Gauge-invariant preparations for transfer tomography

At the chosen harmonic apply the same canonical shear to the real
cosine and sine oscillators. This preserves the residual translation
constraint and requires changing only one site. -/
noncomputable section
namespace ADM.Gowdy.Endpoints
open Weyl Product UV Physical
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

def shear (l : ℝ) : Step := ⟨1,0,l,1⟩

theorem shear_det (l : ℝ) : (shear l).det = 1 := by simp [shear,Step.det]

def kick (i : ℕ) (l : ℝ) : Op Sector :=
  let U₀ := U (shear l) (shear_det l)
  site Position₂.h i (Weyl.pair U₀ U₀)

theorem kick_rotate (θ : ℕ → ℝ) (i : ℕ) (l : ℝ) (x : Sector) :
    rotate θ (kick i l x) = kick i l (rotate θ x) :=
  implement_site Position₂.h _ (Position₂.rotation_restricted θ) i _ _
    (R_commute (θ i) (shear l) (shear_det l)) x

def prepare (i : ℕ) (l : ℝ) : fixed :=
  ⟨kick i l vacuumKet,fun δ => by
    rw [shift,kick_rotate,rotate_vacuum]⟩

theorem prepare_unit (i : ℕ) (l : ℝ) : ‖prepare i l‖ = 1 :=
  ((kick i l).norm_map _).trans Physical.unit

theorem prepare_zero (i : ℕ) : prepare i 0 = Physical.vacuum := by
  have h : Weyl.pair (U (shear 0) (shear_det 0)) (U (shear 0) (shear_det 0)) vacuum₂ = vacuum₂ := by
    rw [vacuum₂,pair_ket₂]
    exact congrArg₂ ket₂ (U_ident _) (U_ident _)
  apply Subtype.ext
  change kick i 0 vacuumKet = vacuumKet
  have he : slot (reference Position₂.h) i vacuum₂ = vacuumKet := slot_self _ _
  rw [kick,← he]
  rw [site_slot,h]

theorem kick_local (i : ℕ) (l : ℝ) (z : Label) (x : Sector) :
    kick i l (Local i z x) = Local i (Label.transfer (shear l) z) (kick i l x) :=
  finite_site Position₂.h (fun _ => Weyl.pair (U (shear l) (shear_det l)) (U (shear l) (shear_det l)))
    i _ _ (pair_covariance _ _ _ (Weyl.covariance _ (shear_det l))
      (Weyl.covariance _ (shear_det l)) z) {i} (by simp) x

#print axioms kick_rotate
#print axioms prepare_unit
#print axioms prepare_zero
#print axioms kick_local
end ADM.Gowdy.Endpoints
