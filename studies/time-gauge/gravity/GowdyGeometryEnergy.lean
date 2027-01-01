import GowdyGeometryMonotone

/-!
# Uniqueness from weighted wave energies in both time directions

The spatial integrals of tE and −E/t are nondecreasing. Hence the
vanishing of the field derivatives on one slice propagates both ways.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory
set_option maxHeartbeats 750000

def up (f : Field) (p : ℝ × ℝ) := p.1 * f p
def down (f : Field) (p : ℝ × ℝ) := -(f p / p.1)

variable {f φ : Field} {s t : ℝ}

theorem Smooth1.upward (h : Smooth1 f) : Smooth1 (up f) :=
  fun p hp => contDiffAt_fst.mul (h p hp)

theorem Smooth1.downward (h : Smooth1 f) : Smooth1 (down f) :=
  fun p hp => ((h p hp).div contDiffAt_fst hp.ne').neg

theorem Periodic.upward (h : Periodic f) : Periodic (up f) := by
  intro t ht x
  simp only [up, h t ht x]

theorem Periodic.downward (h : Periodic f) : Periodic (down f) := by
  intro t ht x
  simp only [down, h t ht x]

theorem up_source (hφ : Smooth2 φ) (hw : Solves φ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (up (energy φ)) p - dx (up (flux φ)) p = p.1 * dx φ p ^ 2 := by
  have h := energy_flux hφ.regular p hp
  rw [hw p hp, mul_zero, add_zero] at h
  have ht : dt (up (energy φ)) p = 1 * energy φ p + p.1 * dt (energy φ) p :=
    ((hasDerivAt_id' p.1).mul (hφ.energy_smooth.t p hp)).deriv
  have hx : dx (up (flux φ)) p = p.1 * dx (flux φ) p :=
    ((hφ.flux_smooth.x p hp).const_mul p.1).deriv
  rw [ht,hx]
  conv_lhs => lhs; lhs; rhs; unfold energy
  linear_combination p.1 * h

theorem down_source (hφ : Smooth2 φ) (hw : Solves φ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (down (energy φ)) p - dx (down (flux φ)) p = dt φ p ^ 2 / p.1 := by
  have h := energy_flux hφ.regular p hp
  rw [hw p hp, mul_zero, add_zero] at h
  have ht : dt (down (energy φ)) p = -((dt (energy φ) p * p.1 - energy φ p * 1) / p.1 ^ 2) :=
    ((hφ.energy_smooth.t p hp).div (hasDerivAt_id' p.1) hp.ne').neg.deriv
  have hx : dx (down (flux φ)) p = -(dx (flux φ) p / p.1) :=
    ((hφ.flux_smooth.x p hp).div_const p.1).neg.deriv
  rw [ht,hx]
  conv_lhs => lhs; arg 1; lhs; rhs; lhs; unfold energy
  field_simp
  linear_combination -2 * h

theorem up_total_mono (hφ : Smooth2 φ) (hw : Solves φ) (hf : Periodic φ)
    (hs : 0 < s) (hst : s ≤ t) (a : ℝ) :
    total (up (energy φ)) s a ≤ total (up (energy φ)) t a := by
  refine total_mono hφ.energy_smooth.upward hφ.flux_smooth.upward
    (hf.flux_eq hφ.regular).upward (fun p hp => sub_nonneg.mp ?_) hs hst a
  rw [up_source hφ hw p hp]
  positivity

theorem down_total_mono (hφ : Smooth2 φ) (hw : Solves φ) (hf : Periodic φ)
    (hs : 0 < s) (hst : s ≤ t) (a : ℝ) :
    total (down (energy φ)) s a ≤ total (down (energy φ)) t a := by
  refine total_mono hφ.energy_smooth.downward hφ.flux_smooth.downward
    (hf.flux_eq hφ.regular).downward (fun p hp => sub_nonneg.mp ?_) hs hst a
  rw [down_source hφ hw p hp]
  positivity

theorem energy_zero (hφ : Smooth2 φ) (hw : Solves φ) (hf : Periodic φ)
    (hs : 0 < s) (hz : ∀ x : ℝ, energy φ (s,x) = 0) (ht : 0 < t) (a : ℝ) :
    energy φ (t,a) = 0 := by
  rcases le_total t s with h | h
  · have he := up_total_mono hφ hw hf ht h a
    have h0 : total (up (energy φ)) s a = 0 := by simp [total, up, hz]
    rw [h0] at he
    have h1 := vanishing_density hφ.energy_smooth.upward ht
      (fun x => by simp only [up, energy]; positivity) a he
    exact (mul_eq_zero.mp h1).resolve_left ht.ne'
  · have he := down_total_mono hφ hw hf hs h a
    have h0 : total (down (energy φ)) s a = 0 := by simp [total, down, hz]
    rw [h0] at he
    have hi : Smooth1 (fun p => energy φ p / p.1) :=
      fun p hp => (hφ.energy_smooth p hp).div contDiffAt_fst hp.ne'
    have h1 := vanishing_density hi ht
      (fun x => by simp only [energy]; positivity) a (by simpa [total,down] using he)
    exact (div_eq_zero_iff.mp h1).resolve_right ht.ne'

theorem derivatives_zero (hφ : Smooth2 φ) (hw : Solves φ) (hf : Periodic φ)
    (hs : 0 < s) (hz : ∀ x : ℝ, energy φ (s,x) = 0) (ht : 0 < t) (a : ℝ) :
    dt φ (t,a) = 0 ∧ dx φ (t,a) = 0 := by
  have h := energy_zero hφ hw hf hs hz ht a
  simp only [energy] at h
  have e := (mul_eq_zero.mp h).resolve_left (by positivity)
  exact ⟨by nlinarith [sq_nonneg (dx φ (t,a))], by nlinarith [sq_nonneg (dt φ (t,a))]⟩

#print axioms up_source
#print axioms down_source
#print axioms up_total_mono
#print axioms down_total_mono
#print axioms energy_zero
#print axioms derivatives_zero

end ADM.Gowdy
