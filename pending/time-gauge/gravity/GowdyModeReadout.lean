import GowdyModeCircle

/-! # A canonical pair recovered from the metric data on one slice

Two antinodes in a fixed spatial phase isolate the amplitude and
its conjugate momentum. These are classical, coordinate-dependent
readings on the specified standing-wave family. -/
noncomputable section
namespace ADM.Gowdy.Mode
set_option maxHeartbeats 750000

variable {k t : ℝ} (m : Mode k)

def contrast (k θ : ℝ) (f : Field) (t : ℝ) :=
  (f (t,-θ/k) - f (t,(Real.pi-θ)/k))/2

private theorem phase (hk : k ≠ 0) (θ : ℝ) :
    Real.cos (k * (-θ/k) + θ) = 1 ∧ Real.cos (k * ((Real.pi-θ)/k) + θ) = -1 := by
  rw [show k * (-θ/k) + θ = 0 by field_simp; ring,
    show k * ((Real.pi-θ)/k) + θ = Real.pi by field_simp; ring,
    Real.cos_zero, Real.cos_pi]
  exact ⟨rfl,rfl⟩

theorem contrast_phi (hk : k ≠ 0) (a b θ t : ℝ) :
    contrast k θ (m.phi a b θ) t = m.q t := by
  simp only [contrast, phi, (phase hk θ).1, (phase hk θ).2]
  ring

theorem contrast_momentum (hk : k ≠ 0) (a b θ : ℝ) (ht : 0 < t) :
    t * contrast k θ (dt (m.phi a b θ)) t = m.p t := by
  simp only [contrast, m.phi_dt a b θ ht, (phase hk θ).1, (phase hk θ).2]
  field_simp
  ring

/-- Nonzero mode data cannot disappear simultaneously from both
the field and its time derivative on any positive slice. -/
theorem spatially_nontrivial (hk : k ≠ 0) (a b θ : ℝ) (ht : 0 < t)
    (h : m.q 1 ≠ 0 ∨ m.p 1 ≠ 0) :
    contrast k θ (m.phi a b θ) t ≠ 0 ∨ contrast k θ (dt (m.phi a b θ)) t ≠ 0 := by
  by_contra! he
  have hq := (m.contrast_phi hk a b θ t).symm.trans he.1
  have hp := (m.contrast_momentum hk a b θ ht).symm
  rw [he.2, mul_zero] at hp
  have left := m.wronskian (mode k 0 1) ht
  have right := m.wronskian (mode k 1 0) ht
  simp [hq,hp] at left right
  exact h.elim (fun h0 => h0 left.symm) (fun h0 => h0 right)

#print axioms contrast_phi
#print axioms contrast_momentum
#print axioms spatially_nontrivial
end ADM.Gowdy.Mode
