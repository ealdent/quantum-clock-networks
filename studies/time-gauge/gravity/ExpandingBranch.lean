import ExpandingRicci

/-! # Exact late-volume decomposition for both signs of the gravitational branch -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

def phaseNormal (t c a : ℝ) (u : Interaction) (Λ : ℝ) (r : R) :=
  ricciTilt a t (volumeTilt c t (scaled t u Λ r))

variable {u : Interaction} {κ b d c a Λ : ℝ}

theorem ricciTilt_add (a t : ℝ) (A B : Op) :
    ricciTilt a t (A+B) = ricciTilt a t A + ricciTilt a t B := tilt_add _ _ _ _

theorem ricciTilt_mult (a t : ℝ) (x : ℂ) (U : L) :
    ricciTilt a t (x • mult U) = x • mult U := by
  rw [ricciTilt,tilt_smul,tilt_mult]

theorem ricciTilt_cubic (a t : ℝ) (x : ℂ) (b : ℝ) (r : R) :
    ricciTilt a t (x • cubic b r) = x • cubic b r := by
  rw [ricciTilt,cubic,tilt_smul,tilt_coeff]

theorem branch_eq (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4) (r : R) (t : ℝ) :
    phaseNormal t c a u Λ r =
    carrier κ c r + ex (-2/3*t) • feedback a r + ex (-t) • cubic b r +
      ex (-4/3*t) • spatialChange a r + ex (-2*t) • remnant d r := by
  rw [phaseNormal,volume_eq h hc,ricciTilt_add,ricciTilt_add,ricciTilt_add,ricciTilt_add,
    ricciTilt_mult,ricciTilt_mult,ricciTilt_cubic,ricci_cancel a c κ r t ha,
    ricci_rest,spatialChange,smul_add]
  abel

theorem two_thirds (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4) (r : R) :
    Series (2/3) (fun t => phaseNormal t c a u Λ r - carrier κ c r) := by
  have k (A B C D E : Op) : A+B+C+D+E-A = B+C+D+E := by abel
  simp only [branch_eq h hc ha,k]
  have hB : Series (2/3) (fun t => ex (-2/3*t) • feedback a r) := by
    simpa only [neg_div] using Series.term (feedback a r) _ (le_refl (2/3))
  have hC : Series (2/3) (fun t => ex (-t) • cubic b r) := by
    simpa only [neg_one_mul] using Series.term (cubic b r) 1 (by norm_num : (2/3:ℝ) ≤ 1)
  have hD : Series (2/3) (fun t => ex (-4/3*t) • spatialChange a r) := by
    simpa only [neg_div] using Series.term (spatialChange a r) (4/3) (by norm_num : (2/3:ℝ) ≤ 4/3)
  exact ((hB.add hC).add hD).add (.term _ 2 (by norm_num))

theorem branch_limit (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4) (r : R) :
    Reaches (fun t => phaseNormal t c a u Λ r) (carrier κ c r) :=
  Reaches.of_sub ((two_thirds h hc ha r).limit (by norm_num))

#print axioms branch_eq
#print axioms two_thirds
#print axioms branch_limit

end ADM.Quantum.Response
