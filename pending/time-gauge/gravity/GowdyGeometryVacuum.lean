import GowdyGeometryRicci
import GowdyGeometryConstraints

/-!
# Equivalence of the vacuum and reduced equations

At an isolated point the second-order equation for γ is necessary.
On the positive-time domain it follows from the two first-order constraints
and the wave equation. Both directions are implications of Ricci = 0
computed from the metric.
-/

noncomputable section
namespace ADM.Gowdy
set_option maxHeartbeats 800000

variable {φ γ : Field} (hφ : Regular φ) (hγ : Regular γ)
include hφ hγ

theorem ricci_zero_iff (p : ℝ × ℝ) (hp : 0 < p.1) :
    (∀ i j, Ric φ γ i j p = 0) ↔
      wave φ p = 0 ∧ dt γ p = energy φ p ∧ dx γ p = flux φ p ∧ secondary φ γ p = 0 := by
  constructor
  · intro h
    have he (i j : Four) : components φ γ p i j = 0 := (Ric_eq hφ hγ p hp i j).symm.trans (h i j)
    have h33 : ratioZ φ γ p * wave φ p / 2 = 0 := he 3 3
    have hz : ratioZ φ γ p ≠ 0 := (div_pos (fiberZ_pos φ p) (base_pos φ γ p)).ne'
    have hw := (mul_eq_zero.mp (show ratioZ φ γ p * wave φ p = 0 by linarith)).resolve_left hz
    have h01 : (dx γ p - flux φ p) / (2*p.1) = 0 := he 0 1
    have h00 : (dt γ p - energy φ p) / (2*p.1) +
        (wave φ p - secondary φ γ p) / 2 = 0 := he 0 0
    have h11 : (dt γ p - energy φ p) / (2*p.1) -
        (wave φ p - secondary φ γ p) / 2 = 0 := he 1 1
    have hsum : (dt γ p - energy φ p) / (2*p.1) = 0 := by linarith
    have ht : 2 * p.1 ≠ 0 := by positivity
    exact ⟨hw, sub_eq_zero.mp ((div_eq_zero_iff.mp hsum).resolve_right ht),
      sub_eq_zero.mp ((div_eq_zero_iff.mp h01).resolve_right ht), by linarith⟩
  · rintro ⟨hw, ht, hx, hs⟩ i j
    rw [Ric_eq hφ hγ p hp]
    fin_cases i <;> fin_cases j <;> simp [components, hw, ht, hx, hs]

theorem vacuum_iff : Vacuum φ γ ↔ Reduced φ γ := by
  constructor
  · intro h p hp
    obtain ⟨hw, ht, hx, _⟩ := (ricci_zero_iff hφ hγ p hp).mp (h p hp)
    exact ⟨hw, ht, hx⟩
  · intro h p hp
    obtain ⟨hw, ht, hx⟩ := h p hp
    exact (ricci_zero_iff hφ hγ p hp).mpr ⟨hw, ht, hx, h.secondary_eq hφ p hp⟩

#print axioms ricci_zero_iff
#print axioms vacuum_iff

end ADM.Gowdy
