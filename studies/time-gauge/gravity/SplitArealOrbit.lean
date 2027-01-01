import SplitAreal
import GowdyOrbitRead

/-! # The relational metric slope as the label of an exact physical ray -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

open Gowdy (halfPlane)
variable {φ γ ψ η : Field}

open Gowdy.OrbitRead (chance Equivalent full)
open scoped InnerProductSpace

def selected (p t : ℝ) (φ : Field) (x : ℝ) := deriv (lengthSq p t φ x) 1

theorem selected_eq (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) :
    selected p t φ = profile p a := funext fun x => (length_rate hp ht h x).deriv

theorem label_transfer (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ)
    {r : ℝ} (hr : 0 < r) (i : ℕ) :
    let hT := mul_pos (start_pos hp ht) hr
    Gowdy.ArealLabel.read (start p t*r) (Gowdy.Cauchy.snapshot h.field hT) i =
      Gowdy.Weyl.Label.transfer (Gowdy.Fock.transfer ⟨start p t,start_pos hp ht⟩
        ⟨start p t*r,hT⟩ i) (Gowdy.ArealLabel.label (start p t) (selected p t φ) i) := by
  rw [selected_eq hp ht h]
  exact Gowdy.ArealLabel.development _ _ h _

variable {b : R}

theorem ray_iff (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ)
    (k : Evolved p t b ψ η) {d : ℝ} (hd : d ≠ 0) :
    ‖⟪full (start p t) (selected p t ψ) d,full (start p t) (selected p t φ) d⟫_ℂ‖^2 = 1 ↔
      Equivalent (selected p t φ) (selected p t ψ) := by
  rw [selected_eq hp ht h,selected_eq hp ht k]
  exact Gowdy.OrbitRead.same_ray (start_pos hp ht) ((profile_smooth p a).of_le (by simp))
    (profile_periodic p a) ((profile_smooth p b).of_le (by simp)) (profile_periodic p b) hd

#print axioms selected_eq
#print axioms label_transfer
#print axioms ray_iff

end ADM.Split.Areal
