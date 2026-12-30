import ExpandingFourthModes
import ExpandingFourthRigidity

/-! # Nontriviality and uniqueness of the phase coefficient -/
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

variable {κ c a s : ℝ}

theorem coefficient_iff (h : a*c = -4) :
    Solves κ c a (s • density) ↔ s = a^3 := by
  constructor
  · intro p
    have w : scaleAt (ofLabel (s • density)) = (-1/2:ℝ) • ofLabel (s • density) := by
      rw [map_smul,map_smul,density_weight,smul_comm]
    have e := unique h (metric_scaled metric_density s) w p
    rw [map_smul] at e
    exact smul_left_injective ℝ density_nonzero e
  · rintro rfl
    exact particular κ h

theorem nonzero_feedback (ha : a ≠ 0) : ∃ r, feedback a r ≠ 0 := by
  by_contra! h
  apply density_nonzero
  apply Subtype.ext
  funext z
  have e := h (sigma z)
  rw [feedback_exact,← density_eq] at e
  have k := congrArg (fun T : Op => (T seed).val z) e
  change (a:ℂ)^2 * (mult (Half.lapse (sigma z) * density) seed).val z = 0 at k
  rw [mult_seed,atom_apply] at k
  have hz := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp k).resolve_left
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha)))
  change avg (region.read z (Half.lapse (sigma z) * density)) = 0 at hz
  rw [map_mul (region.read z),lapse_unit,one_mul] at hz
  exact hz

/-- Before the correction the two-thirds exponent is sharp for some
fixed lapse, with a wave and configuration witness. -/
theorem sharp_two_thirds {u : Interaction} {Λ b d : ℝ} (h : Model u κ b d) (hc : Branch Λ c)
    (ha : a*c = -4) :
    ∃ r p z, ∃ y : ℂ, y ≠ 0 ∧
      Tendsto (fun t => ex (2/3*t) *
        ((phaseNormal t c a u Λ r - carrier κ c r) p).val z) atTop (𝓝 y) := by
  have hn : a ≠ 0 := by intro e; rw [e,zero_mul] at ha; norm_num at ha
  obtain ⟨r,hr⟩ := nonzero_feedback hn
  obtain ⟨p,z,hz⟩ : ∃ (p : Wave) (z : Q), (feedback a r p).val z ≠ 0 := by
    by_contra! h0
    exact hr (LinearMap.ext fun p => Subtype.ext (funext (h0 p)))
  refine ⟨r,p,z,_,hz,?_⟩
  have hb : Reaches (fun t => ex (-1/3*t) • cubic b r) 0 := .decay (by norm_num) _
  have hs : Reaches (fun t => ex (-2/3*t) • spatialChange a r) 0 := .decay (by norm_num) _
  have hd : Reaches (fun t => ex (-4/3*t) • remnant d r) 0 := .decay (by norm_num) _
  have ht := (((Reaches.constant (feedback a r)).add hb).add hs).add hd
  have e (t : ℝ) : ex (2/3*t) • (phaseNormal t c a u Λ r - carrier κ c r) =
      feedback a r + ex (-1/3*t) • cubic b r + ex (-2/3*t) • spatialChange a r +
        ex (-4/3*t) • remnant d r := by
    rw [branch_eq h hc ha]
    have sub (A B C D E : Op) : A+B+C+D+E-A = B+C+D+E := by abel
    rw [sub,show -t = (-1:ℝ)*t by ring]
    simp only [smul_add,smul_smul,product_ex,
      show (2/3:ℝ) + -2/3 = 0 by norm_num,zero_mul,ex_zero,one_smul,
      show (2/3:ℝ) + -1 = -1/3 by norm_num,show (2/3:ℝ) + -4/3 = -2/3 by norm_num,
      show (2/3:ℝ) + -2 = -4/3 by norm_num]
  change Tendsto (fun t => ((ex (2/3*t) •
    (phaseNormal t c a u Λ r - carrier κ c r)) p).val z) _ _
  simp only [e]
  simpa only [add_zero] using ht p z

#print axioms coefficient_iff
#print axioms nonzero_feedback
#print axioms sharp_two_thirds
end ADM.Quantum.Response.Fourth
