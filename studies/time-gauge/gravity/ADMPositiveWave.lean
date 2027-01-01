import ADMPositiveDual
import ADMQuantumAlgebra

/-!
# No nonzero positive solution on the complex ADM test domain

The hypotheses are evaluations of a complex-linear functional on actual
test waves. Requiring real nonnegative values on squares of real tests
suffices. Reality on every real test follows by polarization and is not
a separate hypothesis.
-/
noncomputable section
namespace ADM.Quantum
open Wheeler TorusSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

theorem realWave_val (F : Poly L) (z : Q) :
    (region.realWave F).val z = (Poly.ev (region.calculus.value z) F : ℂ) := by
  simp [Region.realWave, Domain.wave, Domain.amp]

theorem realWave_add (F G : Poly L) :
    region.realWave (.add F G) = region.realWave F + region.realWave G := by
  apply Subtype.ext
  funext z
  rw [Submodule.coe_add, Pi.add_apply, realWave_val, realWave_val, realWave_val,
    Poly.ev_add, Complex.ofReal_add]

theorem realWave_scale (c : ℝ) (F : Poly L) :
    region.realWave (.mul (.lit c) F) = (c : ℂ) • region.realWave F := by
  apply Subtype.ext
  funext z
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, realWave_val, realWave_val,
    Poly.ev_mul, Poly.ev_lit, Complex.ofReal_mul, smul_eq_mul]

/-- The real tests span the common complex polynomial domain. -/
theorem wave_span {K : Type} [AddCommGroup K] [Module ℂ K] (j : Wave →ₗ[ℂ] K)
    (hz : ∀ F, j (region.realWave F) = 0) : j = 0 := by
  apply LinearMap.ext
  intro p
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  have e : Domain.wave region.calculus.value a b =
      region.realWave a + Complex.I • region.realWave b := by
    apply Subtype.ext
    funext z
    rw [Submodule.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      realWave_val, realWave_val]
    rfl
  rw [e, map_add, map_smul, hz, hz, smul_zero, add_zero]
  rfl

theorem ordered_realWave (U : L) (β : ℝ) (F : Poly L) :
    orderedNormal U β (region.realWave F) = region.realWave (orderedPoly U β F) := by
  rw [orderedNormal, Positivity.corrected, LinearMap.add_apply, LinearMap.smul_apply,
    Region.realWave, Calculus.H_wave, Domain.Preserves.op_wave]
  apply Subtype.ext
  funext z
  rw [Submodule.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, realWave_val]
  simp [Domain.wave, Domain.amp, orderedPoly]

theorem shift_realWave (X : Vec R) (F : Poly L) :
    D X (region.realWave F) = -Complex.I • region.realWave (Poly.delta (tangent X).S F) := by
  rw [D, Region.realWave, Calculus.D_wave]
  rfl

/-- Positivity on the real squares of the domain. -/
def PositiveSquares (ℓ : Wave →ₗ[ℂ] ℂ) : Prop :=
  ∀ F, ∃ r : ℝ, 0 ≤ r ∧ ℓ (region.realWave (.mul F F)) = (r : ℂ)

variable {ℓ : Wave →ₗ[ℂ] ℂ}

def realDual (ℓ : Wave →ₗ[ℂ] ℂ) (F : Poly L) := (ℓ (region.realWave F)).re

theorem PositiveSquares.real (h : PositiveSquares ℓ) :
    PositiveDual region.calculus.value (realDual ℓ) where
  respect := by
    intro F G e
    have hs : region.realWave F = region.realWave G := by
      apply Subtype.ext
      funext z
      rw [realWave_val, realWave_val, e z]
    rw [realDual, hs]
    rfl
  add := by
    intro F G
    simp only [realDual, realWave_add, map_add, Complex.add_re]
  scale := by
    intro c F
    simp [realDual, realWave_scale, Complex.mul_re]
  square := by
    intro F
    obtain ⟨r, hr, he⟩ := h F
    simpa only [realDual, he, Complex.ofReal_re] using hr

theorem PositiveSquares.zero (h : PositiveSquares ℓ) (hz : realDual ℓ = 0) : ℓ = 0 := by
  have hs (F : Poly L) : ℓ (region.realWave (.mul F F)) = 0 := by
    obtain ⟨r, _, he⟩ := h F
    have er := congrFun hz (.mul F F)
    change (ℓ (region.realWave (.mul F F))).re = 0 at er
    rw [he, Complex.ofReal_re] at er
    rw [he, er, Complex.ofReal_zero]
  apply wave_span
  intro F
  let G : Poly L := .add F (.lit 1)
  have e : region.realWave (.mul G G) = region.realWave (.mul F F) +
      2 • region.realWave F + region.realWave (.mul (.lit 1) (.lit 1)) := by
    rw [two_smul]
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_add, Pi.add_apply, realWave_val, G, Poly.ev_mul,
      Poly.ev_lit, Poly.ev_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
    ring
  have he := hs G
  rw [e, two_smul, map_add, map_add, map_add, hs, hs, zero_add, add_zero] at he
  exact FieldTest.twice_zero he

theorem ordered_positive_wave_zero (U : L) (β : ℝ) (h : PositiveSquares ℓ)
    (hH : ∀ p, ℓ (orderedNormal U β p) = 0)
    (hD : ∀ X p, ℓ (D X p) = 0) : ℓ = 0 := by
  apply h.zero
  apply ordered_positive_dual_zero U β h.real
  · intro F
    rw [realDual, ← ordered_realWave, hH, Complex.zero_re]
  · intro X F
    have e := hD X (region.realWave F)
    rw [shift_realWave, map_smul, smul_eq_mul] at e
    rw [realDual, (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.zero_re]

theorem positive_wave_zero (u : Interaction) (Λ : ℝ) (h : PositiveSquares ℓ)
    (hH : ∀ p, ℓ (H u Λ 1 p) = 0)
    (hD : ∀ X p, ℓ (D X p) = 0) : ℓ = 0 := by
  refine ordered_positive_wave_zero (potentialDensity u Λ 1) 0 h ?_ hD
  simpa only [orderedNormal, Positivity.corrected, Complex.ofReal_zero, zero_smul,
    add_zero, H, normal] using hH

#print axioms wave_span
#print axioms ordered_realWave
#print axioms shift_realWave
#print axioms PositiveSquares.real
#print axioms PositiveSquares.zero
#print axioms ordered_positive_wave_zero
#print axioms positive_wave_zero
end ADM.Quantum
