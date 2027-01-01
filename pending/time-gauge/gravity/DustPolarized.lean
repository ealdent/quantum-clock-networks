import DustSpatial

/-! # Polarizing the common-weight bracket

Each equal-weight relation uses the off-shell operator theorem. Expanding
the equality at w+r gives the two crossed commutators together, with no
assumption that either mixed commutator closes separately.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (u : Interaction) (Λ : ℝ) (T f : R) (w r : L)

def C (ψ : Wave) : Wave :=
  gen u Λ (region.constant T * w) (gen u Λ (region.constant f * r) ψ) -
  gen u Λ (region.constant f * r) (gen u Λ (region.constant T * w) ψ)

/-- The two factors of −i reverse the order in the common-weight
Hamiltonian commutator. Hence the shift is S(f,T). -/
theorem C_common (hw : Ultralocal w) (ψ : Wave) :
    C u Λ T f w w ψ =
      Complex.I • Calculus.D (localShift (region.constant f * w) (region.constant T * w)) ψ := by
  have h := LinearMap.congr_fun (common_HH u Λ f T hw) ψ
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
  have n (v : Wave) : (-1:ℂ) • v = -v := neg_one_smul ℂ v
  simp only [C, gen_apply, map_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, n]
  rw [neg_sub_neg]
  exact h

theorem C_diagonal (hw : Ultralocal w) (ψ : Wave) (z : Q) :
    (C u Λ T f w w ψ).val z =
      (spatial (region.read z (w*w) • (g z).metricShift f T) ψ).val z := by
  rw [C_common u Λ T f w hw, common_shift_at]

theorem C_expand (ψ : Wave) :
    C u Λ T f (w+r) (w+r) ψ = C u Λ T f w w ψ + C u Λ T f w r ψ +
      C u Λ T f r w ψ + C u Λ T f r r ψ := by
  simp only [C, mul_add, map_add, LinearMap.add_apply]
  abel

theorem polarized (hw : Ultralocal w) (hr : Ultralocal r) (ψ : Wave) (z : Q) :
    (C u Λ T f w r ψ).val z + (C u Λ T f r w ψ).val z =
      2 * (spatial (region.read z (w*r) • (g z).metricShift f T) ψ).val z := by
  have hs : Ultralocal (w + r) := by
    intro q a v
    rw [Region.velocity_add, Region.velocity_add, hw, hr, mul_add]
  have h := C_diagonal u Λ T f (w+r) hs ψ z
  rw [C_expand, show (w+r)*(w+r) = w*w+w*r+w*r+r*r by ring] at h
  simp only [map_add, add_smul, spatial_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    C_diagonal u Λ T f w hw, C_diagonal u Λ T f r hr] at h
  linear_combination h

#print axioms C_common
#print axioms C_diagonal
#print axioms C_expand
#print axioms polarized
end ADM.Quantum.Dust
