import GowdyGeometry
import GowdyModeReadout

/-! # Exact, inhomogeneous, curved toroidal vacuum solutions -/
noncomputable section
namespace ADM.Gowdy.Mode
open scoped ContDiff
set_option maxHeartbeats 860000
variable {k : ℕ} (m n : Mode (k:ℝ))

theorem torus_vacuum_iff (hk : 0 < k) (a b : ℝ) :
    (∃ γ : Field, Regular γ ∧ Vacuum (m.pairPhi n a b) γ ∧ Toroidal (m.pairPhi n a b) γ) ↔
    m.angular n = 0 := by
  rw [← m.circle_iff n hk a b]
  constructor
  · rintro ⟨γ,hγ,hv,hp⟩
    exact ⟨γ,hγ,(vacuum_iff (m.pairPhi_regular n a b) hγ).mp hv,(toroidal_iff.mp hp).2⟩
  · rintro ⟨γ,hγ,hv,hp⟩
    exact ⟨γ,hγ,(vacuum_iff (m.pairPhi_regular n a b) hγ).mpr hv,
      toroidal_iff.mpr ⟨fun t _ => m.pairPhi_periodic n a b t,hp⟩⟩

theorem standing_vacuum (hk : 0 < k) (a b d θ : ℝ)
    (h : m.q 1 ≠ 0 ∨ m.p 1 ≠ 0) :
    let φ := m.phi a b θ
    let γ := m.gamma b d θ
    Vacuum φ γ ∧ Toroidal φ γ ∧ CurvedSlices φ γ ∧
    ∀ p : ℝ × ℝ, 0 < p.1 →
      area φ γ p = p.1 ∧ gradientNorm (inverse φ γ) (area φ γ) p < 0 := by
  obtain ⟨hφ,hγ,hred,hper,hper'⟩ := m.toroidal a b d θ
  have hv := (vacuum_iff hφ hγ).mpr hred
  have hf : Periodic (m.phi a b θ) := fun t _ => hper t
  refine ⟨hv,toroidal_iff.mpr ⟨hf, fun t _ => hper' t⟩,?_,
    fun p hp => ⟨area_eq _ _ p hp,area_timelike _ _ p hp⟩⟩
  have hs : Smooth2 (m.phi a b θ) := fun p hp =>
    ((m.phi_smooth a b θ p hp).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  apply curved_of_variation hs hγ hv hf (s := 1) zero_lt_one
    (x := -θ/k) (y := (Real.pi-θ)/k)
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rcases m.spatially_nontrivial hn a b θ zero_lt_one h with h₁|h₂
  · left; intro he
    exact h₁ (by rw [contrast,he,sub_self,zero_div])
  · right; intro he
    exact h₂ (by rw [contrast,he,sub_self,zero_div])

#print axioms torus_vacuum_iff
#print axioms standing_vacuum
end ADM.Gowdy.Mode
