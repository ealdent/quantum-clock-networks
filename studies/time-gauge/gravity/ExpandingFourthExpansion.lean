import ExpandingFourthOrder

/-! # Exact dressed equation after cancellation of the fourth-order feedback -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

def normal4 (t c a : ℝ) (u : Interaction) (Λ : ℝ) (r : R) : Op :=
  phase a t (phaseNormal t c a u Λ r)

def damped4 (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (r : R) : Op :=
  tilt (exponentH c m) square (normal4 t c a u Λ r)

variable {u : Interaction} {κ b d c a m Λ : ℝ}

theorem corrected_eq (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4)
    (r : R) (t : ℝ) :
    normal4 t c a u Λ r =
      carrier κ c r + ex (-t) • cubic b r +
      ex (-4/3*t) • spatialChange a r + ex (-2*t) • (remnant d r + sixth a r) +
      ex (-8/3*t) • nextDrift a d r + ex (-10/3*t) • nextPair a d r := by
  have add (X Y : Op) : phase a t (X+Y) = phase a t X + phase a t Y := tilt_add _ _ _ _
  have mul (s : ℂ) (X : Op) : phase a t (s • X) = s • phase a t X := tilt_smul _ _ _ _
  have cubic_fix : phase a t (cubic b r) = cubic b r := tilt_coeff _ _ _ _
  rw [normal4,branch_eq h hc ha,add,add,add,add,phase_carrier ha,
    mul _ (feedback a r),phase_feedback,mul _ (cubic b r),cubic_fix,phase_spatial,
    phase_remainder,smul_add]
  abel

theorem after_cubic (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4)
    (r : R) :
    Series (4/3) (fun t => normal4 t c a u Λ r - carrier κ c r - ex (-t) • cubic b r) := by
  have e (B C D E F G : Op) : B+C+D+E+F+G-B-C = D+E+F+G := by abel
  simp only [corrected_eq h hc ha,e]
  have h₁ : Series (4/3) (fun t => ex (-4/3*t) • spatialChange a r) := by
    simpa only [neg_div] using Series.term (spatialChange a r) _ (le_refl (4/3))
  have h₂ := Series.term (remnant d r + sixth a r) 2 (by norm_num : (4/3:ℝ) ≤ 2)
  have h₃ := Series.term (nextDrift a d r) (8/3) (by norm_num : (4/3:ℝ) ≤ 8/3)
  have h₄ := Series.term (nextPair a d r) (10/3) (by norm_num : (4/3:ℝ) ≤ 10/3)
  simpa only [neg_div] using ((h₁.add h₂).add h₃).add h₄

theorem corrected_tracks (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4)
    (r : R) : Tracks 1 (fun t => normal4 t c a u Λ r) (carrier κ c r) := by
  have e (B C D E F G : Op) : B+C+D+E+F+G-B = C+D+E+F+G := by abel
  unfold Tracks
  simp only [corrected_eq h hc ha,e]
  have h₀ := Series.term (cubic b r) 1 (le_refl 1)
  have h₁ := Series.term (spatialChange a r) (4/3) (by norm_num : (1:ℝ) ≤ 4/3)
  have h₂ := Series.term (remnant d r + sixth a r) 2 (by norm_num : (1:ℝ) ≤ 2)
  have h₃ := Series.term (nextDrift a d r) (8/3) (by norm_num : (1:ℝ) ≤ 8/3)
  have h₄ := Series.term (nextPair a d r) (10/3) (by norm_num : (1:ℝ) ≤ 10/3)
  simpa only [neg_one_mul,neg_div] using (((h₀.add h₁).add h₂).add h₃).add h₄

theorem even_tracks (h : Model u κ 0 d) (hc : Branch Λ c) (ha : a*c = -4)
    (r : R) : Tracks (4/3) (fun t => normal4 t c a u Λ r) (carrier κ c r) := by
  have e : cubic 0 r = 0 := by rw [cubic,coeffOp,zero_div,Complex.ofReal_zero,zero_smul]
  unfold Tracks
  simpa only [e,smul_zero,show ∀ T : Op, T - 0 = T by intro; abel] using after_cubic h hc ha r

theorem damped_tracks (h : Model u κ b d) (hc : Branch Λ c) (ha : a*c = -4)
    (hm : κ = m^2 + rateH c^2) (r : R) :
    Tracks 1 (fun t => damped4 t c a m u Λ r) (limitNormal c m r) := by
  rw [← vacuum_eq hm]
  exact (corrected_tracks h hc ha r).tilted _ _

theorem even_damped_tracks (h : Model u κ 0 d) (hc : Branch Λ c) (ha : a*c = -4)
    (hm : κ = m^2 + rateH c^2) (r : R) :
    Tracks (4/3) (fun t => damped4 t c a m u Λ r) (limitNormal c m r) := by
  rw [← vacuum_eq hm]
  exact (even_tracks h hc ha r).tilted _ _

#print axioms corrected_eq
#print axioms after_cubic
#print axioms corrected_tracks
#print axioms even_tracks
#print axioms damped_tracks
#print axioms even_damped_tracks
end ADM.Quantum.Response.Fourth
